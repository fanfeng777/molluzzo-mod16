import Formula
import EndCount

/-!
The representative proof of the second difference, independently of the
two-shift argument. We first interchange the finite sum over representatives
with the triangular sum, then count each fiber, then sum the active fibers.
-/
namespace Representative
set_option maxHeartbeats 1000000
private theorem zero_line (n : Nat) : lineSum n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lineSum, ih, Nat.zero_add]

private theorem zero_tri (n : Nat) : triSum n (fun _ _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triSum, zero_line, ih]

private theorem line_single (n y z c : Nat) (he : y+z+1=n) :
    lineSum n (fun j k => if j=y ∧ k=z then c else 0) = c := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    cases y with
    | zero =>
      have eq : z=n := by omega
      subst z
      simp only [lineSum, and_self, if_true, Nat.succ_ne_zero, false_and, if_false,
        zero_line, Nat.add_zero]
    | succ y =>
      rw [lineSum]
      simp only [Nat.zero_ne_add_one, false_and, if_false, Nat.zero_add, Nat.succ.injEq]
      exact ih _ (by omega)

private theorem tri_single (n x y z c : Nat) (he : x+y+z+1=n) :
    triSum n (fun i j k => if i=x ∧ j=y ∧ k=z then c else 0) = c := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases x with
    | zero =>
      rw [triSum]
      simp only [true_and, Nat.succ_ne_zero, false_and, if_false, zero_tri, Nat.add_zero]
      exact line_single _ _ _ _ (by omega)
    | succ x =>
      rw [triSum]
      simp only [Nat.zero_ne_add_one, false_and, if_false, zero_line, Nat.zero_add,
        Nat.succ.injEq]
      exact ih _ (by omega)

private theorem tri_list (n c : Nat) (qs : List Triple)
    (nd : qs.Nodup) (pl : ∀ q ∈ qs, q.1+q.2.1+q.2.2+1=n) :
    triSum n (fun i j k => if (i,j,k) ∈ qs then c else 0) = qs.length*c := by
  induction qs with
  | nil => simp [zero_tri]
  | cons q qs ih =>
    obtain ⟨x,y,z⟩ := q
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have eq : x+y+z+1=n := pl (x,y,z) (by simp)
    have tail := ih nd' (fun a ha => pl a (List.mem_cons_of_mem _ ha))
    have split : triSum n (fun i j k => if (i,j,k) ∈ (x,y,z)::qs then c else 0) =
        triSum n (fun i j k => if i=x ∧ j=y ∧ k=z then c else 0) +
        triSum n (fun i j k => if (i,j,k) ∈ qs then c else 0) := by
      rw [← tri_add]
      apply tri_congr_on
      intro i j k _
      by_cases h : i=x ∧ j=y ∧ k=z
      · rcases h with ⟨rfl,rfl,rfl⟩
        simp [out]
      · simp [List.mem_cons, Prod.mk.injEq, h]
    rw [split, tri_single _ _ _ _ _ eq, tail, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem commute (n a m : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    triSum n (fun i j k => sumFrom a m (fun x => F x i j k)) =
      sumFrom a m (fun x => triSum n (F x)) := by
  induction m generalizing a with
  | zero => simp only [sumFrom, zero_tri]
  | succ m ih => simp only [sumFrom, tri_add, ih]

private theorem select (a m x : Nat) (f : Nat → Nat) (hl : a ≤ x) (hu : x<a+m) :
    sumFrom a m (fun y => if y=x then f y else 0) = f x := by
  have zeros (b d : Nat) (hb : x < b) :
      sumFrom b d (fun y => if y=x then f y else 0) = 0 := by
    induction d generalizing b with
    | zero => rfl
    | succ d ih =>
      rw [sumFrom, if_neg (show b≠x by omega), ih _ (by omega)]
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [sumFrom]
    by_cases h : a=x
    · rw [if_pos h, zeros _ _ (by omega), Nat.add_zero, h]
    · rw [if_neg h, Nat.zero_add, ih _ (by omega) (by omega)]

private abbrev F3 := Nat → Nat → Nat → Nat
private def allReps (p h l r : Nat) (w : F3) :=
  sumFrom 0 (h+p) (fun i => sumFrom 0 (l+p) (fun j => sumFrom 0 (r+p) (w i j)))

private def part (f : F3) (p h l r N i j k : Nat) :=
  triSum N (fun x y z =>
    if i=reduce p h x ∧ j=reduce p l y ∧ k=reduce p r z then f x y z else 0)

private theorem partition_sum (f : F3) (p h l r N : Nat) (hp : 0<p) :
    triSum N f = allReps p h l r (part f p h l r N) := by
  let F := fun i j k x y z =>
    if i=reduce p h x ∧ j=reduce p l y ∧ k=reduce p r z then f x y z else 0
  have ex : allReps p h l r (part f p h l r N) =
      triSum N (fun x y z => allReps p h l r (fun i j k => F i j k x y z)) := by
    unfold allReps
    rw [commute]
    apply sumFrom_congr
    intro i _ _
    rw [commute]
    apply sumFrom_congr
    intro j _ _
    rw [commute]
    rfl
  rw [ex]
  apply tri_congr_on
  intro x y z _
  let a := reduce p h x
  let b := reduce p l y
  let c := reduce p r z
  have e0 (u m : Nat) (q : Nat → Nat) (he : ∀ j, u≤j → j<u+m → q j=0) :
      sumFrom u m q = 0 := by
    induction m generalizing u with
    | zero => rfl
    | succ m ih =>
      rw [sumFrom, he u (by omega) (by omega), ih (u+1) (by
        intro j hl hu
        exact he j (by omega) (by omega))]
  have ei : a < 0+(h+p) := by simpa only [Nat.zero_add] using (reduce_spec p h x hp).1
  have ej : b < 0+(l+p) := by simpa only [Nat.zero_add] using (reduce_spec p l y hp).1
  have ek : c < 0+(r+p) := by simpa only [Nat.zero_add] using (reduce_spec p r z hp).1
  have project (m d v : Nat) (q : Nat → Nat) (hd : d<0+m)
      (hg : q d=v) (hz : ∀ i, i≠d → q i=0) : sumFrom 0 m q=v := by
    rw [← hg, ← select 0 m d q (by omega) hd]
    apply sumFrom_congr
    intro i _ _
    split
    · rfl
    · exact hz i (by assumption)
  symm
  unfold allReps
  apply project _ a _ _ ei
  · apply project _ b _ _ ej
    · apply project _ c _ _ ek
      · simp [F,a,b,c]
      · intro k hk
        simp [F,a,b,c] at hk ⊢
        simp [hk]
    · intro j hj
      apply e0
      intro k _ _
      simp only [F, show j≠reduce p l y from hj, false_and, and_false, if_false]
  · intro i hi
    apply e0
    intro j _ _
    apply e0
    intro k _ _
    simp only [F, show i≠reduce p h x from hi, false_and, if_false]

variable {p n h l r i j k : Nat}

private theorem part_value (f : F3) (t : Nat)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hs : h+l+r ≤ n+1)
    (hi : i<h+p) (hj : j<l+p) (hk : k<r+p)
    (hx : ∀ x y z, h ≤ x → f (x+p) y z = f x y z)
    (hy : ∀ x y z, l ≤ y → f x (y+p) z = f x y z)
    (hz : ∀ x y z, r ≤ z → f x y (z+p) = f x y z) :
    part f p h l r (n+p*t) i j k =
    if (i+j+k)%p=(n-1)%p then
      (lifts p h l r i j k ((i+j+k+1-n)/p) t).length * f i j k else 0 := by
  have hp : 0<p := by omega
  unfold part
  split
  · rename_i hc
    have he := (boundary p n h l r i j k hn hnp hs hi hj hk hc).2.2.2.2.1
    let e := (i+j+k+1-n)/p
    have mem (q : Triple) := mem_lifts p n h l r i j k e t q hp hi hj hk he
    rw [← tri_list (n+p*t) (f i j k) _ (lifts_nodup _ _ _ _ _ _ _ _ _ hp hi hj hk)
      (fun q hq => ((mem q).mp hq).2)]
    apply tri_congr_on
    intro x y z hplane
    change x+y+z+1=n+p*t at hplane
    by_cases hr : reducesTo p h l r i j k (x,y,z)
    · rw [if_pos ((mem (x,y,z)).mpr ⟨hr,hplane⟩)]
      rw [if_pos (And.intro hr.1.symm (And.intro hr.2.1.symm hr.2.2.symm))]
      exact constant_on_fiber f _ _ _ _ _ _ _ (x,y,z) hp hr hx hy hz
    · rw [if_neg (show (x,y,z) ∉ lifts p h l r i j k e t from fun he => hr ((mem _).mp he).1)]
      exact if_neg (fun he => hr ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩)
  · rename_i hc
    refine Eq.trans ?_ (zero_tri (n+p*t))
    apply tri_congr_on
    intro x y z hplane
    split
    · rename_i he
      have hr : reducesTo p h l r i j k (x,y,z) := ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩
      have eq := (encode_spec _ _ _ _ _ _ _ _ hp hr).2.2
      change x+y+z=i+j+k+p*_ at eq
      have z1 : x+y+z = n-1+p*t := by omega
      rw [eq] at z1
      have mod := congrArg (fun a => a%p) z1
      simp only [Nat.add_mul_mod_self_left] at mod
      exact (hc mod).elim
    · rfl

private def core (f : F3) (p n h l r i j k : Nat) :=
  if h≤i ∧ l≤j ∧ r≤k ∧ (i+j+k)%p=(n-1)%p then f i j k else 0

private theorem part_second (f : F3) (t : Nat)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hs : h+l+r ≤ n+1)
    (hi : i<h+p) (hj : j<l+p) (hk : k<r+p)
    (hx : ∀ x y z, h ≤ x → f (x+p) y z = f x y z)
    (hy : ∀ x y z, l ≤ y → f x (y+p) z = f x y z)
    (hz : ∀ x y z, r ≤ z → f x y (z+p) = f x y z) :
    part f p h l r (n+p*(t+2)) i j k + part f p h l r (n+p*t) i j k =
    part f p h l r (n+p*(t+1)) i j k + part f p h l r (n+p*(t+1)) i j k +
      core f p n h l r i j k := by
  have he (u : Nat) := part_value f u hn hnp hs hi hj hk hx hy hz
  rw [he,he,he,core]
  by_cases hc : (i+j+k)%p=(n-1)%p
  · simp only [hc, if_true, and_true]
    have d := lifts_second p n h l r i j k t hn hnp hs hi hj hk hc
    dsimp only at d
    rw [← Nat.add_mul, d, Nat.add_mul, Nat.two_mul, Nat.add_mul]
    split <;> simp
  · simp [hc]

private theorem sum_add (a m : Nat) (f g : Nat → Nat) :
    sumFrom a m (fun i => f i + g i) = sumFrom a m f + sumFrom a m g := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [sumFrom, ih, sumFrom, sumFrom]; omega

private theorem reps_add (p h l r : Nat) (f g : F3) :
    allReps p h l r f + allReps p h l r g =
      allReps p h l r (fun i j k => f i j k + g i j k) := by
  simp only [allReps, sum_add]

private theorem sum_zero (a m : Nat) : sumFrom a m (fun _ => 0) = 0 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [sumFrom, ih]

private theorem skip (b p : Nat) (f : Nat → Nat) (hz : ∀ y, y<b → f y=0) :
    sumFrom 0 (b+p) f = sumFrom b p f := by
  have hskip (a s : Nat) (e : a+s=b) : sumFrom a (s+p) f = sumFrom b p f := by
    induction s generalizing a with
    | zero => rw [Nat.zero_add, show a=b by omega]
    | succ s ih =>
      rw [Nat.succ_add, sumFrom, hz a (by omega), Nat.zero_add, ih (a+1) (by omega)]
  exact hskip 0 b (by omega)

private theorem core_sum (f : F3) (g : Nat → Nat → Nat) (hn : 1≤n) (hp : 0<p)
    (hc : ∀ i j k, l≤j → r≤k → (i+j+k+1)%p=n%p → f i j k=g i j) :
    allReps p h l r (core f p n h l r) = boxSum h l p g := by
  unfold allReps boxSum
  rw [skip h p _ (by
    intro i hi
    have z : core f p n h l r i = fun _ _ => 0 := by
      funext j k
      simp [core,Nat.not_le.mpr hi]
    simp only [z,sum_zero])]
  apply sumFrom_congr
  intro i hi _
  rw [skip l p _ (by
    intro j hj
    have z : core f p n h l r i j = fun _ => 0 := by
      funext k
      simp [core,Nat.not_le.mpr hj]
    simp only [z,sum_zero])]
  apply sumFrom_congr
  intro j hj _
  rw [skip r p _ (by
    intro k hk
    simp [core,Nat.not_le.mpr hk])]
  obtain ⟨z,hz,hz',he,hu⟩ := unique_last p r i j (n-1) hp
  have eq : (i+j+z+1)%p=n%p := by
    rw [Nat.add_mod, he, ← Nat.add_mod, Nat.sub_add_cancel hn]
  rw [← hc i j z hj hz eq, ← select r p z (f i j) hz hz']
  apply sumFrom_congr
  intro k hk hk'
  unfold core
  by_cases e : k=z
  · subst k
    simp [hi,hj,hk,he]
  · have hne : (i+j+k)%p ≠ (n-1)%p := fun hm => e (hu k hk hk' hm)
    simp [hne,e]

/-- Sum the multiplicities in Section 3. This proof does not invoke the
independent inclusion-exclusion theorem tri_second. -/
theorem by_representatives (f : Nat → Nat → Nat → Nat) (g : Nat → Nat → Nat)
    (p n h l r t : Nat) (hn : 1≤n) (hnp : n≤p) (hs : h+l+r≤n+1)
    (hx : ∀ x y z, h ≤ x → f (x+p) y z = f x y z)
    (hy : ∀ x y z, l ≤ y → f x (y+p) z = f x y z)
    (hz : ∀ x y z, r ≤ z → f x y (z+p) = f x y z)
    (hc : ∀ i j k, l≤j → r≤k → (i+j+k+1)%p=n%p → f i j k=g i j) :
    triSum (n+p*(t+2)) f + triSum (n+p*t) f =
      2*triSum (n+p*(t+1)) f + boxSum h l p g := by
  have hp : 0<p := by omega
  rw [partition_sum f p h l r _ hp, partition_sum f p h l r _ hp,
    partition_sum f p h l r _ hp, ← core_sum f g hn hp hc, Nat.two_mul,
    reps_add, reps_add, reps_add]
  apply sumFrom_congr
  intro i _ hi
  apply sumFrom_congr
  intro j _ hj
  apply sumFrom_congr
  intro k _ hk
  exact part_second f t hn hnp hs (by omega) (by omega) (by omega) hx hy hz

end Representative

namespace Ends
universe u
variable {G : Type u}

/-- Equation (4) from the paper, now with the full representative summation. -/
theorem count_by_representatives (A : Group G) {p n h L s R : Nat}
    {U B V : Nat → G} (ht : Tests A p L s R h U B V)
    (hn : 1≤n) (hnp : n≤p) (hr : n=L+s+R) (hs : h+L+R≤n+1)
    (weight : G → Nat) (t : Nat) :
    C A p L R (n+p*(t+2)) U B V weight + C A p L R (n+p*t) U B V weight =
    2*C A p L R (n+p*(t+1)) U B V weight + Q A p h B weight := by
  have hp : 0<p := by omega
  have hf := Representative.by_representatives
    (fun i j k => weight (H A p L s R U B V i j k))
    (fun i j => weight (rows A.add (Z p B) i (j-L)))
    p n h L R t hn hnp hs
    (fun i j k hi => congrArg weight (H_period_i A hp ht i j k hi))
    (fun i j k hj => congrArg weight (H_period_j A hp U B V s R i j k hj))
    (fun i j k hk => congrArg weight (H_period_k A p U B V L s i j k hk))
    (fun _ _ _ hj hk e => congrArg weight (H_center A hp U B V hj hk
      (e.trans (congrArg (fun x => x%p) hr))))
  have eq (v : Nat) : (n+p*v)%p = (L+s+R)%p := by
    rw [Nat.add_mul_mod_self_left, hr]
  have ct (v : Nat) := count_on_plane A hp U B V (by omega : L+R ≤ n+p*v) (eq v) weight
  rw [ct,ct,ct,shifted_Q] at hf
  exact hf

end Ends

#print axioms Ends.count_by_representatives

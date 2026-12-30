import Second

/-!
Closed form and representative counts for Section 3.

The first part deduces the formula directly from the second difference.
The second part enumerates the nonnegative period multipliers in the
representative argument independently of the rectangle proof in Second.
-/

theorem sumFrom_reindex (a b m : Nat) (q : Nat → Nat) :
    sumFrom (a+b) m q = sumFrom b m (fun i => q (a+i)) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [sumFrom, sumFrom, Nat.add_assoc, ih]

theorem boxSum_reindex (h l p : Nat) (g : Nat → Nat → Nat) :
    boxSum h l p g = boxSum h 0 p (fun i j => g i (l+j)) := by
  apply sumFrom_congr
  intro i _ _
  exact sumFrom_reindex l 0 p (g i)

theorem boxSum_sub (h l p : Nat) (g : Nat → Nat → Nat) :
    boxSum h l p (fun i j => g i (j-l)) = boxSum h 0 p g := by
  rw [boxSum_reindex h l]
  simp only [Nat.add_sub_cancel_left]

def chooseTwo (t : Nat) : Nat := t * (t-1) / 2

theorem chooseTwo_succ (t : Nat) : chooseTwo (t+1) = chooseTwo t + t := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [chooseTwo, Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add,
      Nat.one_mul, Nat.mul_one]
    omega

/--
The affine term is expressed by moving t * C 0 to the left.
The identity therefore includes sequences with C 1 < C 0.
-/
theorem second_formula (C : Nat → Nat) (Q : Nat)
    (step : ∀ t, C (t+2) + C t = 2 * C (t+1) + Q) (t : Nat) :
    C t + t * C 0 = C 0 + t * C 1 + chooseTwo t * Q := by
  have first : ∀ u, C (u+1) + C 0 = C u + C 1 + u * Q := by
    intro u
    induction u with
    | zero => simp [Nat.add_comm]
    | succ u ih =>
      have hs := step u
      rw [show u+2 = u+1+1 by omega] at hs
      rw [Nat.succ_mul]
      omega
  induction t with
  | zero => simp [chooseTwo]
  | succ t ih =>
    have hs := first t
    rw [Nat.succ_mul, Nat.succ_mul, chooseTwo_succ, Nat.add_mul]
    omega

/-- Closed formula on a progression, with the box indexed from column zero. -/
theorem tri_formula (f : Nat → Nat → Nat → Nat) (g : Nat → Nat → Nat)
    (p h l r n : Nat) (hp : 0 < p) (hn : h+l+r ≤ n+1)
    (hi : ∀ i j k, h ≤ i → f (i+p) j k = f i j k)
    (hj : ∀ i j k, l ≤ j → f i (j+p) k = f i j k)
    (hk : ∀ i j k, r ≤ k → f i j (k+p) = f i j k)
    (hg : ∀ i j k, l ≤ j → r ≤ k → (i+j+k+1)%p=n%p → f i j k = g i (j-l))
    (t : Nat) :
    triSum (n+p*t) f + t * triSum n f =
      triSum n f + t * triSum (n+p) f + chooseTwo t * boxSum h 0 p g := by
  have step : ∀ u, triSum (n+p*(u+2)) f + triSum (n+p*u) f =
      2 * triSum (n+p*(u+1)) f + boxSum h 0 p g := by
    intro u
    have e := tri_second f (fun i j => g i (j-l)) p h l r (n+p*u) hp
      (by omega) hi hj hk (by
        intro i j k hl hr hc
        rw [Nat.add_mul_mod_self_left] at hc
        exact hg i j k hl hr hc)
    rw [boxSum_sub] at e
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
    exact e
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] using
    second_formula (fun u => triSum (n+p*u) f) (boxSum h 0 p g) step t

namespace Representative

/-- Coordinates below b are fixed. Coordinates at least b may gain full periods. -/
def active (b x : Nat) : Nat := if b ≤ x then 1 else 0

def activeCount (h l r i j k : Nat) : Nat := active h i + active l j + active r k

def reduce (p b x : Nat) : Nat := if x < b then x else b + (x-b)%p

def multiplier (p b x : Nat) : Nat := (x-b)/p

theorem reduce_spec (p b x : Nat) (hp : 0 < p) :
    reduce p b x < b+p ∧ x = reduce p b x + p * multiplier p b x ∧
      (reduce p b x < b → multiplier p b x = 0) := by
  by_cases hx : x < b
  · simp [reduce, multiplier, hx, Nat.sub_eq_zero_of_le (by omega : x ≤ b)]
    omega
  · have he := Nat.mod_add_div (x-b) p
    have hm := Nat.mod_lt (x-b) hp
    simp only [reduce, multiplier, hx, if_false]
    omega

theorem lift_spec (p b i a : Nat) (hp : 0 < p) (hi : i < b+p) (ha : i < b → a=0) :
    reduce p b (i+p*a) = i ∧ multiplier p b (i+p*a) = a := by
  by_cases h : i < b
  · rw [ha h]
    simp [reduce, multiplier, h, Nat.sub_eq_zero_of_le (by omega : i ≤ b)]
  · have h₁ : ¬ i+p*a < b := by omega
    have h₂ : i-b < p := by omega
    simp only [reduce, multiplier, h₁, if_false, show i+p*a-b = i-b+p*a by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₂, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt h₂]
    omega

private theorem coord_bound (p b x : Nat) (hx : x < b+p) :
    x+1 ≤ b+p*active b x ∧ active b x ≤ 1 := by
  by_cases h : b ≤ x <;> simp [active, h] <;> omega

/--
With S = h+l+r and starting length n, this is the bound
n-1 ≤ M ≤ S-3+p*d together with M+1=n+p*e and 0 ≤ e < d.
All inequalities are written without truncated subtraction.
-/
theorem boundary (p n h l r i j k : Nat)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hs : h+l+r ≤ n+1)
    (hi : i < h+p) (hj : j < l+p) (hk : k < r+p)
    (hc : (i+j+k)%p = (n-1)%p) :
    let M := i+j+k
    let d := activeCount h l r i j k
    let e := (M+1-n)/p
    n ≤ M+1 ∧ M+3 ≤ h+l+r+p*d ∧ 1 ≤ d ∧ d ≤ 3 ∧ M+1 = n+p*e ∧ e < d := by
  dsimp only
  have hp : 0 < p := by omega
  have h1 := coord_bound p h i hi
  have h2 := coord_bound p l j hj
  have h3 := coord_bound p r k hk
  have hu : i+j+k+3 ≤ h+l+r+p*activeCount h l r i j k := by
    simp only [activeCount, Nat.mul_add]
    omega
  have hd : activeCount h l r i j k ≤ 3 := by
    unfold activeCount
    omega
  have hM := Nat.mod_add_div (i+j+k) p
  rw [hc, Nat.mod_eq_of_lt (show n-1 < p by omega)] at hM
  have he : (i+j+k+1-n)/p = (i+j+k)/p := by
    rw [show i+j+k+1-n = p*((i+j+k)/p) by omega, Nat.mul_div_cancel_left _ hp]
  have hed : (i+j+k)/p < activeCount h l r i j k := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  have hz := Nat.zero_le ((i+j+k)/p)
  rw [he]
  omega

/-- Increase the first multiplier of a nonempty vector by one. -/
private def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x+1) :: xs

private theorem bump_nil (xs : List Nat) : bump xs = [] ↔ xs = [] := by
  cases xs <;> simp [bump]

private theorem bump_zero (xs ys : List Nat) : bump xs ≠ 0 :: ys := by
  cases xs <;> simp [bump]

private theorem bump_succ (xs ys : List Nat) (y : Nat) :
    bump xs = (y+1) :: ys ↔ xs = y :: ys := by
  cases xs <;> simp [bump]

/--
All lists of d nonnegative multipliers with sum m.
Partition by whether the first entry is zero or positive.
-/
def ways : Nat → Nat → List (List Nat)
  | 0, m => if m=0 then [[]] else []
  | d+1, 0 => (ways d 0).map (List.cons 0)
  | d+1, m+1 => (ways d (m+1)).map (List.cons 0) ++ (ways (d+1) m).map bump
termination_by d m => d+m

theorem mem_ways (xs : List Nat) (d m : Nat) :
    xs ∈ ways d m ↔ xs.length = d ∧ xs.sum = m := by
  induction d generalizing xs m with
  | zero =>
    cases xs <;> cases m <;> simp [ways]
  | succ d ih =>
    induction m generalizing xs with
    | zero =>
      cases xs with
      | nil => simp [ways]
      | cons x xs =>
        cases x <;> simp [ways, ih]
    | succ m im =>
      rw [ways]
      cases xs with
      | nil => simp [List.mem_map, bump_nil, im]
      | cons x xs =>
        cases x with
        | zero => simp [List.mem_map, bump_zero, ih]
        | succ x =>
          simp only [List.mem_append, List.mem_map, List.cons.injEq, bump_succ]
          simp [im, Nat.succ_add]

private theorem map_nodup_on {α β : Type} (f : α → β) (xs : List α) (hs : xs.Nodup)
    (inj : ∀ x, x ∈ xs → ∀ y, y ∈ xs → f x = f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hs
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hs.2 (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hs.1 ((inj y (by simp [hy]) x (by simp) he) ▸ hy)

theorem ways_nodup (d m : Nat) : (ways d m).Nodup := by
  have cons_inj : ∀ x y : List Nat, 0 :: x = 0 :: y → x = y := by simp
  have bump_inj : ∀ x y, bump x = bump y → x = y := by
    intro x y
    cases x <;> cases y <;> simp [bump]
  induction d generalizing m with
  | zero => cases m <;> simp [ways]
  | succ d ih =>
    induction m with
    | zero =>
      rw [ways]
      exact map_nodup_on _ _ (ih 0) (fun x _ y _ => cons_inj x y)
    | succ m im =>
      rw [ways, List.nodup_append]
      refine ⟨map_nodup_on _ _ (ih (m+1)) (fun x _ y _ => cons_inj x y),
        map_nodup_on _ _ im (fun x _ y _ => bump_inj x y), ?_⟩
      intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      exact (bump_zero y x).symm

theorem ways_zero (d : Nat) : (ways d 0).length = 1 := by
  induction d with
  | zero => simp [ways]
  | succ d ih => rw [ways, List.length_map, ih]

theorem ways_one (m : Nat) : (ways 1 m).length = 1 := by
  induction m with
  | zero => exact ways_zero 1
  | succ m ih =>
    rw [ways, List.length_append, List.length_map, List.length_map, ih]
    simp [ways]

theorem ways_two (m : Nat) : (ways 2 m).length = m+1 := by
  induction m with
  | zero => exact ways_zero 2
  | succ m ih =>
    rw [ways, List.length_append, List.length_map, List.length_map, ih, ways_one]
    omega

theorem ways_three (m : Nat) : (ways 3 m).length = (m+1)*(m+2)/2 := by
  induction m with
  | zero => exact ways_zero 3
  | succ m ih =>
    rw [ways, List.length_append, List.length_map, List.length_map, ih, ways_two]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_two]
    omega

/-- The offset e must be paid before allocating periods to the active coordinates. -/
def solutions (d e t : Nat) : List (List Nat) :=
  if e ≤ t then ways d (t-e) else []

theorem mem_solutions (xs : List Nat) (d e t : Nat) :
    xs ∈ solutions d e t ↔ xs.length = d ∧ e + xs.sum = t := by
  by_cases h : e ≤ t
  · rw [solutions, if_pos h, mem_ways]
    omega
  · rw [solutions, if_neg h]
    simp
    omega

theorem solutions_nodup (d e t : Nat) : (solutions d e t).Nodup := by
  by_cases h : e ≤ t
  · rw [solutions, if_pos h]
    exact ways_nodup _ _
  · simp [solutions, h]

def multiplicity (d e t : Nat) : Nat := (solutions d e t).length

theorem before_offset (d e t : Nat) (h : t < e) : multiplicity d e t = 0 := by
  simp [multiplicity, solutions, Nat.not_le.mpr h]

theorem count_one (e t : Nat) (h : e ≤ t) : multiplicity 1 e t = 1 := by
  rw [multiplicity, solutions, if_pos h, ways_one]

theorem count_two (e t : Nat) (h : e ≤ t) : multiplicity 2 e t = t-e+1 := by
  rw [multiplicity, solutions, if_pos h, ways_two]

theorem count_three (e t : Nat) (h : e ≤ t) :
    multiplicity 3 e t = (t-e+1)*(t-e+2)/2 := by
  rw [multiplicity, solutions, if_pos h, ways_three]

theorem shifted_two (e t : Nat) : multiplicity 2 e t = t+1-e := by
  by_cases h : e ≤ t
  · rw [count_two e t h]
    omega
  · rw [before_offset 2 e t (by omega)]
    omega

theorem shifted_three (e t : Nat) :
    multiplicity 3 e t = chooseTwo (t+2-e) := by
  by_cases h : e ≤ t
  · rw [count_three e t h, chooseTwo, show t+2-e = t-e+2 by omega,
      show t-e+2-1 = t-e+1 by omega, Nat.mul_comm]
  · rw [before_offset 3 e t (by omega)]
    have hsmall : t+2-e=0 ∨ t+2-e=1 := by omega
    rcases hsmall with hu | hu <;> rw [hu] <;> rfl

theorem second_one (e t : Nat) (he : e < 1) :
    multiplicity 1 e (t+2) + multiplicity 1 e t = 2 * multiplicity 1 e (t+1) := by
  rw [count_one e (t+2) (by omega), count_one e t (by omega), count_one e (t+1) (by omega)]

theorem second_two (e t : Nat) (he : e < 2) :
    multiplicity 2 e (t+2) + multiplicity 2 e t = 2 * multiplicity 2 e (t+1) := by
  rw [shifted_two, shifted_two, shifted_two]
  omega

theorem second_three (e t : Nat) (he : e < 3) :
    multiplicity 3 e (t+2) + multiplicity 3 e t = 2 * multiplicity 3 e (t+1) + 1 := by
  rw [shifted_three, shifted_three, shifted_three,
    show t+2+2-e=(t+2-e)+1+1 by omega, show t+1+2-e=(t+2-e)+1 by omega,
    chooseTwo_succ, chooseTwo_succ]
  omega

/- Relate each multiplier list to a unique triple on the actual plane. -/

private def push (b i x : Nat) (xs : List Nat) : List Nat :=
  if b ≤ i then x :: xs else xs

private def slot (b i : Nat) (xs : List Nat) : Nat :=
  if b ≤ i then xs.headD 0 else 0

private def rest (b i : Nat) (xs : List Nat) : List Nat :=
  if b ≤ i then xs.tail else xs

private theorem push_spec (b i x : Nat) (xs : List Nat) (hz : i < b → x = 0) :
    slot b i (push b i x xs) = x ∧ rest b i (push b i x xs) = xs ∧
      (push b i x xs).length = active b i + xs.length ∧
      (push b i x xs).sum = x + xs.sum := by
  by_cases h : b ≤ i
  · simp [slot, rest, push, active, h, Nat.add_comm]
  · simp [slot, rest, push, active, h, hz (by omega)]

private theorem slot_spec (b i : Nat) (xs : List Nat) (hl : active b i ≤ xs.length) :
    (i < b → slot b i xs = 0) ∧ push b i (slot b i xs) (rest b i xs) = xs ∧
      active b i + (rest b i xs).length = xs.length := by
  by_cases h : b ≤ i
  · cases xs with
    | nil => simp [active, h] at hl
    | cons x xs => simp [slot, rest, push, active, h, Nat.not_lt.mpr h, Nat.add_comm]
  · simp [slot, rest, push, active, h]

abbrev Triple := Nat × Nat × Nat

def reducesTo (p h l r i j k : Nat) (q : Triple) : Prop :=
  reduce p h q.1 = i ∧ reduce p l q.2.1 = j ∧ reduce p r q.2.2 = k

/-- List the period multipliers in active coordinates only, in coordinate order. -/
def encode (p h l r i j k : Nat) (q : Triple) : List Nat :=
  push h i (multiplier p h q.1)
    (push l j (multiplier p l q.2.1) (push r k (multiplier p r q.2.2) []))

/-- Add the prescribed multiples of p to the active coordinates. -/
def decode (p h l r i j k : Nat) (xs : List Nat) : Triple :=
  let ys := rest h i xs
  let zs := rest l j ys
  (i+p*slot h i xs, j+p*slot l j ys, k+p*slot r k zs)

theorem decode_spec (p h l r i j k : Nat) (xs : List Nat)
    (hp : 0 < p) (hi : i < h+p) (hj : j < l+p) (hk : k < r+p)
    (hl : xs.length = activeCount h l r i j k) :
    reducesTo p h l r i j k (decode p h l r i j k xs) ∧
      encode p h l r i j k (decode p h l r i j k xs) = xs := by
  unfold activeCount at hl
  let ys := rest h i xs
  let zs := rest l j ys
  obtain ⟨ha, ea, la⟩ := slot_spec h i xs (by omega)
  change active h i + ys.length = xs.length at la
  obtain ⟨hb, eb, lb⟩ := slot_spec l j ys (by omega)
  change active l j + zs.length = ys.length at lb
  obtain ⟨hc, ec, lc⟩ := slot_spec r k zs (by omega)
  have eh : rest r k zs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [eh] at ec
  have pi := lift_spec p h i _ hp hi ha
  have pj := lift_spec p l j _ hp hj hb
  have pk := lift_spec p r k _ hp hk hc
  refine ⟨⟨pi.1, pj.1, pk.1⟩, ?_⟩
  change push h i (multiplier p h (i+p*slot h i xs))
    (push l j (multiplier p l (j+p*slot l j ys))
      (push r k (multiplier p r (k+p*slot r k zs)) [])) = xs
  rw [pi.2, pj.2, pk.2, ec]
  exact (congrArg (push h i (slot h i xs)) eb).trans ea

theorem encode_spec (p h l r i j k : Nat) (q : Triple)
    (hp : 0 < p) (hq : reducesTo p h l r i j k q) :
    decode p h l r i j k (encode p h l r i j k q) = q ∧
      (encode p h l r i j k q).length = activeCount h l r i j k ∧
      q.1+q.2.1+q.2.2 = i+j+k+p*(encode p h l r i j k q).sum := by
  rcases q with ⟨x,y,z⟩
  rcases hq with ⟨rfl,rfl,rfl⟩
  obtain ⟨_, ex, hx⟩ := reduce_spec p h x hp
  obtain ⟨_, ey, hy⟩ := reduce_spec p l y hp
  obtain ⟨_, ez, hz⟩ := reduce_spec p r z hp
  have pc := push_spec _ _ _ [] hz
  have pb := push_spec _ _ _ (push r (reduce p r z) (multiplier p r z) []) hy
  have pa := push_spec _ _ _ (push l (reduce p l y) (multiplier p l y)
    (push r (reduce p r z) (multiplier p r z) [])) hx
  dsimp only [decode, encode, activeCount]
  rw [pa.1, pa.2.1, pb.1, pb.2.1, pc.1]
  rw [pa.2.2.1, pb.2.2.1, pc.2.2.1, pa.2.2.2, pb.2.2.2, pc.2.2.2]
  simp only [List.length_nil, List.sum_nil, Nat.add_zero, Nat.mul_add]
  exact ⟨by rw [← ex, ← ey, ← ez], by omega, by omega⟩

/-- All actual triples of one representative at the specified step. -/
def lifts (p h l r i j k e t : Nat) : List Triple :=
  (solutions (activeCount h l r i j k) e t).map (decode p h l r i j k)

theorem lifts_nodup (p h l r i j k e t : Nat)
    (hp : 0 < p) (hi : i < h+p) (hj : j < l+p) (hk : k < r+p) :
    (lifts p h l r i j k e t).Nodup := by
  apply map_nodup_on _ _ (solutions_nodup _ _ _)
  intro x hx y hy hxy
  have ex := (decode_spec _ _ _ _ _ _ _ x hp hi hj hk ((mem_solutions _ _ _ _).mp hx).1).2
  have ey := (decode_spec _ _ _ _ _ _ _ y hp hi hj hk ((mem_solutions _ _ _ _).mp hy).1).2
  exact ex.symm.trans ((congrArg (encode p h l r i j k) hxy).trans ey)

theorem mem_lifts (p n h l r i j k e t : Nat) (q : Triple)
    (hp : 0 < p) (hi : i < h+p) (hj : j < l+p) (hk : k < r+p)
    (he : i+j+k+1 = n+p*e) :
    q ∈ lifts p h l r i j k e t ↔
      reducesTo p h l r i j k q ∧ q.1+q.2.1+q.2.2+1 = n+p*t := by
  rw [lifts, List.mem_map]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    obtain ⟨hl, hs⟩ := (mem_solutions _ _ _ _).mp hxs
    obtain ⟨hr, ep⟩ := decode_spec _ _ _ _ _ _ _ xs hp hi hj hk hl
    have ee := (encode_spec _ _ _ _ _ _ _ _ hp hr).2.2
    rw [ep] at ee
    refine ⟨hr, ?_⟩
    rw [← hs, Nat.mul_add]
    omega
  · rintro ⟨hr, hq⟩
    obtain ⟨eq, hl, es⟩ := encode_spec _ _ _ _ _ _ _ _ hp hr
    refine ⟨_, (mem_solutions _ _ _ _).mpr ⟨hl, ?_⟩, eq⟩
    apply Nat.mul_left_cancel hp
    rw [Nat.mul_add]
    omega

theorem lifts_length (p h l r i j k e t : Nat) :
    (lifts p h l r i j k e t).length = multiplicity (activeCount h l r i j k) e t :=
  List.length_map _

/-- The second difference of the size of a representative's actual fiber. -/
theorem lifts_second (p n h l r i j k t : Nat)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hs : h+l+r ≤ n+1)
    (hi : i < h+p) (hj : j < l+p) (hk : k < r+p)
    (hc : (i+j+k)%p = (n-1)%p) :
    let e := (i+j+k+1-n)/p
    (lifts p h l r i j k e (t+2)).length + (lifts p h l r i j k e t).length =
      2 * (lifts p h l r i j k e (t+1)).length + if h ≤ i ∧ l ≤ j ∧ r ≤ k then 1 else 0 := by
  dsimp only
  obtain ⟨_, _, lo, up, _, he⟩ := boundary p n h l r i j k hn hnp hs hi hj hk hc
  have hall : (h ≤ i ∧ l ≤ j ∧ r ≤ k) ↔ activeCount h l r i j k = 3 := by
    unfold activeCount active
    split <;> split <;> split <;> omega
  simp only [lifts_length, hall]
  have hd : activeCount h l r i j k = 1 ∨ activeCount h l r i j k = 2 ∨
      activeCount h l r i j k = 3 := by omega
  rcases hd with hd | hd | hd
  · rw [hd, if_neg (by decide : ¬(1:Nat)=3), Nat.add_zero]
    exact second_one _ _ (by omega)
  · rw [hd, if_neg (by decide : ¬(2:Nat)=3), Nat.add_zero]
    exact second_two _ _ (by omega)
  · rw [hd, if_pos rfl]
    exact second_three _ _ (by omega)

private theorem periodic_forward (f : Nat → Nat) (p b y a : Nat)
    (h : ∀ x, b ≤ x → f (x+p) = f x) (hz : y < b → a=0) : f (y+p*a) = f y := by
  by_cases hy : y < b
  · simp [hz hy]
  · clear hz
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h (y+p*a) (by omega), ih]

theorem periodic_reduce (f : Nat → Nat) (p b x : Nat) (hp : 0 < p)
    (h : ∀ y, b ≤ y → f (y+p) = f y) : f x = f (reduce p b x) := by
  obtain ⟨_, ex, hx⟩ := reduce_spec p b x hp
  exact (congrArg f ex).trans (periodic_forward f p b _ _ h hx)

theorem constant_on_fiber (f : Nat → Nat → Nat → Nat) (p h l r i j k : Nat)
    (q : Triple) (hp : 0 < p) (hq : reducesTo p h l r i j k q)
    (hi : ∀ x y z, h ≤ x → f (x+p) y z = f x y z)
    (hj : ∀ x y z, l ≤ y → f x (y+p) z = f x y z)
    (hk : ∀ x y z, r ≤ z → f x y (z+p) = f x y z) :
    f q.1 q.2.1 q.2.2 = f i j k := by
  rcases hq with ⟨rfl,rfl,rfl⟩
  exact (periodic_reduce (fun x => f x q.2.1 q.2.2) p h q.1 hp
    (fun x => hi x _ _)).trans
    ((periodic_reduce (fun y => f _ y q.2.2) p l q.2.1 hp
      (fun y => hj _ y _)).trans (periodic_reduce (f _ _) p r q.2.2 hp (hk _ _)))

/-- The last active coordinate is uniquely determined by the target residue. -/
theorem unique_last (p r i j z : Nat) (hp : 0 < p) :
    ∃ k, r ≤ k ∧ k < r+p ∧ (i+j+k)%p = z%p ∧
      ∀ k', r ≤ k' → k' < r+p → (i+j+k')%p = z%p → k'=k := by
  let m := i+j+r
  let a := (z+p-m%p)%p
  have hm := Nat.mod_lt m hp
  have ha : a < p := Nat.mod_lt _ hp
  have hmod : (m+a)%p = z%p := by
    unfold a
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod m p, show m%p+(z+p-m%p) = z+p by omega,
      Nat.add_mod_right]
  refine ⟨r+a, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.add_assoc]
    exact hmod
  · intro k' hl hu hc
    have he : (m+(k'-r))%p = (m+a)%p := by
      rw [show m+(k'-r) = i+j+k' by unfold m; omega, hc, hmod]
    obtain ⟨x,y,he⟩ := Nat.mod_eq_mod_iff.mp he
    have hr : (k'-r)%p = a%p := Nat.mod_eq_mod_iff.mpr ⟨x,y,by omega⟩
    rw [Nat.mod_eq_of_lt (by omega : k'-r < p), Nat.mod_eq_of_lt ha] at hr
    omega

/--
Each triple on a valid plane belongs to exactly one representative list.
The representative is in the required ranges and satisfies the residue
condition. Its first occurrence has index e smaller than its active count.
-/
theorem plane_partition (p n h l r t : Nat) (q : Triple)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hs : h+l+r ≤ n+1)
    (hplane : q.1+q.2.1+q.2.2+1 = n+p*t) :
    ∃ i j k e, i < h+p ∧ j < l+p ∧ k < r+p ∧ (i+j+k)%p = (n-1)%p ∧
      i+j+k+1 = n+p*e ∧ e < activeCount h l r i j k ∧ q ∈ lifts p h l r i j k e t ∧
      ∀ i' j' k' e', i' < h+p → j' < l+p → k' < r+p → i'+j'+k'+1 = n+p*e' →
        q ∈ lifts p h l r i' j' k' e' t → i'=i ∧ j'=j ∧ k'=k ∧ e'=e := by
  have hp : 0 < p := by omega
  let i := reduce p h q.1
  let j := reduce p l q.2.1
  let k := reduce p r q.2.2
  have hi : i < h+p := (reduce_spec p h q.1 hp).1
  have hj : j < l+p := (reduce_spec p l q.2.1 hp).1
  have hk : k < r+p := (reduce_spec p r q.2.2 hp).1
  have hr : reducesTo p h l r i j k q := ⟨rfl, rfl, rfl⟩
  have hm := (encode_spec _ _ _ _ _ _ _ _ hp hr).2.2
  have hc : (i+j+k)%p = (n-1)%p := by
    have hv : q.1+q.2.1+q.2.2 = n-1+p*t := by omega
    rw [hm] at hv
    have heq := congrArg (fun z => z%p) hv
    simpa only [Nat.add_mul_mod_self_left] using heq
  obtain ⟨_, _, _, _, he, hed⟩ := boundary p n h l r i j k hn hnp hs hi hj hk hc
  refine ⟨i, j, k, _, hi, hj, hk, hc, he, hed, ?_, ?_⟩
  · exact (mem_lifts _ _ _ _ _ _ _ _ _ _ _ hp hi hj hk he).mpr ⟨hr, hplane⟩
  · intro i' j' k' e' hi' hj' hk' he' hq'
    have hu := ((mem_lifts _ _ _ _ _ _ _ _ _ _ _ hp hi' hj' hk' he').mp hq').1
    have ei := hu.1.symm.trans hr.1
    have ej := hu.2.1.symm.trans hr.2.1
    have ek := hu.2.2.symm.trans hr.2.2
    rw [ei, ej, ek] at he'
    exact ⟨ei, ej, ek, Nat.mul_left_cancel hp (by omega)⟩

end Representative

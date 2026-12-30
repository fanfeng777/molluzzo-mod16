import Ends
import Second

/-!
# Second differences and the finite criterion

The sums are written with an arbitrary natural-valued weight. For a
frequency, take the indicator function of a group element. This avoids
any assumption that the group is finite or has decidable equality.
-/
namespace Ends

universe u
variable {G : Type u}

/-- Weighted count in the triangle of the specified top word. -/
def C (A : Group G) (p L R n : Nat) (U B V : Nat → G) (weight : G → Nat) : Nat :=
  triSum n (fun i j _ => weight (rows A.add (word p L R n U B V) i j))

/-- Weighted count in a complete square of the periodic core. -/
def Q (A : Group G) (p h : Nat) (B : Nat → G) (weight : G → Nat) : Nat :=
  boxSum h 0 p (fun i j => weight (rows A.add (Z p B) i j))

variable {p L s R h r n : Nat} {U B V : Nat → G}

private theorem shift_interval (a d m : Nat) (q : Nat → Nat) :
    sumFrom (a+d) m (fun j => q (j-d)) = sumFrom a m q := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [sumFrom, sumFrom, Nat.add_sub_cancel, show a+d+1 = a+1+d by omega, ih]

theorem shifted_Q (A : Group G) (p L h : Nat) (B : Nat → G) (weight : G → Nat) :
    boxSum h L p (fun i j => weight (rows A.add (Z p B) i (j-L))) =
    Q A p h B weight := by
  unfold Q boxSum
  apply sumFrom_congr
  intro i _ _
  simpa only [Nat.zero_add] using
    shift_interval 0 L p (fun j => weight (rows A.add (Z p B) i j))

theorem count_on_plane (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hn : L + R ≤ n) (hc : n % p = (L + s + R) % p) (weight : G → Nat) :
    triSum n (fun i j k => weight (H A p L s R U B V i j k)) =
    C A p L R n U B V weight := by
  apply tri_congr_on
  intro i j k he
  exact congrArg weight (H_triangle A hp U B V hn hc he)

/-- The second difference is one square. The inequality allows the
boundary case n + 1 = h + L + R. -/
theorem count_second (A : Group G) (hp : 0 < p)
    (ht : Tests A p L s R h U B V) (hn : L + R ≤ n)
    (hs : h + L + R ≤ n + 1) (hc : n % p = (L + s + R) % p)
    (weight : G → Nat) :
    C A p L R (n+p+p) U B V weight + C A p L R n U B V weight =
    2 * C A p L R (n+p) U B V weight + Q A p h B weight := by
  have hf := tri_second
    (fun i j k => weight (H A p L s R U B V i j k))
    (fun i j => weight (rows A.add (Z p B) i (j-L)))
    p h L R n hp hs
    (fun i j k hi => congrArg weight (H_period_i A hp ht i j k hi))
    (fun i j k hj => congrArg weight (H_period_j A hp U B V s R i j k hj))
    (fun i j k hk => congrArg weight (H_period_k A p U B V L s i j k hk))
    (fun _ _ _ hj hk e => congrArg weight (H_center A hp U B V hj hk (e.trans hc)))
  have hc₁ : (n+p) % p = (L+s+R) % p := (Nat.add_mod_right n p).trans hc
  have hc₂ : (n+p+p) % p = (L+s+R) % p := (Nat.add_mod_right (n+p) p).trans hc₁
  rw [count_on_plane A hp U B V (by omega) hc₂ weight,
    count_on_plane A hp U B V hn hc weight,
    count_on_plane A hp U B V (by omega) hc₁ weight, shifted_Q] at hf
  exact hf

private theorem binom_step (t : Nat) :
    (t+1)*((t+1)-1)/2 = t*(t-1)/2 + t := by
  have he : (t+1)*((t+1)-1) = t*(t-1) + 2*t := by
    rw [Nat.add_sub_cancel, Nat.succ_mul]
    cases t with
    | zero => decide
    | succ t =>
      rw [Nat.succ_sub_one, Nat.mul_succ (t+1) t]
      omega
  omega

/-- An integral form of the quadratic counting formula, with neither
division by a possibly negative difference nor truncated subtraction of counts. -/
theorem quadratic (c : Nat → Nat) (q : Nat)
    (d : ∀ t, c (t+2) + c t = 2 * c (t+1) + q) (t : Nat) :
    c t + t * c 0 = c 0 + t * c 1 + (t*(t-1)/2) * q := by
  have step (u : Nat) : c (u+1) + c 0 = c u + c 1 + u * q := by
    induction u with
    | zero => simp [Nat.add_comm]
    | succ u ih =>
      have hd : c (u + 1 + 1) + c u = 2 * c (u + 1) + q := d u
      rw [Nat.succ_mul]
      omega
  induction t with
  | zero => simp
  | succ t ih =>
    have st := step t
    rw [Nat.succ_mul t (c 0), Nat.succ_mul t (c 1), binom_step, Nat.add_mul]
    omega

/-- Every weighted count on the progression is determined by the two
initial triangles and the core square. -/
theorem formula (A : Group G) (hp : 0 < p) (ht : Tests A p L s R h U B V)
    (hr : r = L+s+R) (hs : h+L+R ≤ r+1) (a : G → Nat) (t : Nat) :
    C A p L R (r+p*t) U B V a + t * C A p L R r U B V a =
    C A p L R r U B V a + t * C A p L R (r+p) U B V a +
    (t*(t-1)/2) * Q A p h B a := by
  let c := fun j => C A p L R (r+p*j) U B V a
  have hd (j : Nat) : c (j+2) + c j = 2 * c (j+1) + Q A p h B a := by
    have he : (r+p*j) % p = (L+s+R) % p := by
      rw [Nat.add_mul_mod_self_left, hr]
    have e := count_second A hp ht (by omega) (by omega) he a
    simpa only [c, Nat.mul_succ, ← Nat.add_assoc] using e
  simpa only [c, Nat.mul_zero, Nat.mul_one, Nat.add_zero] using
    quadratic c (Q A p h B a) hd t

/-- Equality of the two initial counts and the square counts propagates to
every triangle. In particular, apply this to any two residue indicators. -/
theorem progression (A : Group G) (hp : 0 < p) (ht : Tests A p L s R h U B V)
    (hr : r = L+s+R) (hs : h+L+R ≤ r+1) (a b : G → Nat)
    (e₀ : C A p L R r U B V a = C A p L R r U B V b)
    (e₁ : C A p L R (r+p) U B V a = C A p L R (r+p) U B V b)
    (eq : Q A p h B a = Q A p h B b) (t : Nat) :
    C A p L R (r+p*t) U B V a = C A p L R (r+p*t) U B V b := by
  have ha := formula A hp ht hr hs a t
  have hb := formula A hp ht hr hs b t
  rw [e₀, e₁, eq] at ha
  exact Nat.add_right_cancel (ha.trans hb.symm)

end Ends


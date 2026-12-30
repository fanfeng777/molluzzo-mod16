import Std

/-!
# Two fixed ends of a Steinhaus triangle

This is Section 2 of *Balanced Steinhaus triangles modulo 16*. The arguments
use no cardinality hypothesis on the abelian group. A word of length b is
specified by a function on natural numbers. Only indices below b are used.

To implement a possibly negative column x − y of the periodic sequence,
we use the nonnegative representative shift p x y. We prove its phase
identity before using it.
-/
namespace Ends

universe u

structure Group (G : Type u) where
  add : G → G → G
  neg : G → G
  zero : G
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

variable {G : Type u}

namespace Group

variable (A : Group G)

theorem swap (x y z w : G) :
    A.add (A.add x y) (A.add z w) = A.add (A.add x z) (A.add y w) := by
  rw [A.assoc, ← A.assoc y, A.comm y z, A.assoc z, ← A.assoc]

theorem neg_add (x y : G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  let s := A.add x y
  let t := A.add (A.neg x) (A.neg y)
  have hs : A.add s t = A.zero := by
    dsimp [s, t]
    rw [A.swap, A.add_neg, A.add_neg, A.add_zero]
  calc
    A.neg s = A.add (A.neg s) (A.add s t) := by rw [hs, A.add_zero]
    _ = t := by rw [← A.assoc, A.comm (A.neg s), A.add_neg, A.comm, A.add_zero]

def mix (x y z : G) : G := A.add (A.add x y) (A.neg z)

theorem mix_cancel_right (x y : G) : A.mix x y y = x := by
  unfold mix
  rw [A.assoc, A.add_neg, A.add_zero]

theorem mix_cancel_left (x y : G) : A.mix x y x = y := by
  unfold mix
  rw [A.comm x y, A.assoc, A.add_neg, A.add_zero]

theorem mix_add (x y z a b c : G) :
    A.mix (A.add x a) (A.add y b) (A.add z c) =
    A.add (A.mix x y z) (A.mix a b c) := by
  unfold mix
  rw [A.neg_add, A.swap x a, A.swap (A.add x y) (A.add a b)]

end Group

/-- Iterated adjacent sums. The first argument can be any binary operation. -/
def rows (add : G → G → G) (F : Nat → G) : Nat → Nat → G
  | 0, j => F j
  | i + 1, j => add (rows add F i j) (rows add F i (j + 1))

/-- A natural-number representative of x − y modulo p. -/
def shift (p x y : Nat) : Nat := x + p - y % p

/-- The periodic core indexed from column 0. -/
def Z (p : Nat) (B : Nat → G) (j : Nat) : G := B (j % p)

/-- Left extension. -/
def X (p L : Nat) (U B : Nat → G) (j : Nat) : G :=
  if j < L then U j else Z p B (j - L)

/-- Right extension, traversed from the rightmost letter. -/
def Y (p s R : Nat) (B V : Nat → G) (k : Nat) : G :=
  if k < R then V (R - 1 - k) else Z p B (shift p s (k + 1 - R))

/-- The top word U, followed by n−L−R cyclic letters, then V. -/
def word (p L R n : Nat) (U B V : Nat → G) (j : Nat) : G :=
  if j < L then U j
  else if j < n - R then Z p B (j - L)
  else V (j - (n - R))

/-- The three-coordinate function on the full octant. -/
def H (A : Group G) (p L s R : Nat) (U B V : Nat → G) (i j k : Nat) : G :=
  A.mix (rows A.add (X p L U B) i j)
    (rows A.add (Y p s R B V) i k) (rows A.add (Z p B) i (shift p j L))

variable {p L s R h n i j k : Nat} {U B V : Nat → G}

private theorem congr_add {a b : Nat} (e : a % p = b % p) (c : Nat) :
    (a + c) % p = (b + c) % p := by
  rw [← Nat.mod_add_mod, ← Nat.mod_add_mod b, e]

private theorem cancel_add {a b c : Nat} (e : (a + c) % p = (b + c) % p) :
    a % p = b % p := by
  obtain ⟨d, f, hd⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨d, f, by omega⟩

theorem shift_phase (hp : 0 < p) (x y : Nat) :
    (shift p x y + y) % p = x % p := by
  have he : shift p x y + y % p = x + p :=
    Nat.sub_add_cancel (by have := Nat.mod_lt y hp; omega)
  rw [← Nat.add_mod_mod, he, Nat.add_mod_right]

theorem shift_nonneg (hp : 0 < p) {x y : Nat} (hy : y ≤ x) :
    shift p x y % p = (x - y) % p := by
  apply cancel_add (c := y)
  rw [shift_phase hp, Nat.sub_add_cancel hy]

theorem shift_inc (hp : 0 < p) (j L d : Nat) :
    shift p (j + d) L = shift p j L + d := by
  unfold shift
  have := Nat.mod_lt L hp
  omega

/-- The phase depends only on the residue of the sum of the three coordinates. -/
theorem right_phase (hp : 0 < p) (hk : R ≤ k)
    (hc : (j + k + 1) % p = (L + s + R) % p) :
    shift p s (k + 1 - R) % p = shift p j L % p := by
  apply cancel_add (c := k + 1 - R)
  rw [shift_phase hp]
  apply cancel_add (c := L + R)
  calc
    (s + (L + R)) % p = (L + s + R) % p := by congr 1; omega
    _ = (j + k + 1) % p := hc.symm
    _ = (j + (k + 1)) % p := rfl
    _ = (shift p j L + L + (k + 1)) % p :=
      (congr_add (shift_phase hp j L) (k + 1)).symm
    _ = (shift p j L + (k + 1 - R) + (L + R)) % p := by congr 1; omega

theorem progression_phase (p L s R t : Nat) :
    (L + s + R + p * t) % p = (L + s + R) % p :=
  Nat.add_mul_mod_self_left _ _ _

/-- Columns of the periodic core only depend on their phase at every depth. -/
theorem rows_Z_congr (add : G → G → G) (B : Nat → G) (i : Nat)
    {x y : Nat} (e : x % p = y % p) :
    rows add (Z p B) i x = rows add (Z p B) i y := by
  induction i generalizing x y with
  | zero => exact congrArg B e
  | succ i ih =>
    rw [rows, rows, ih e, ih (congr_add e 1)]

theorem rows_X_center (add : G → G → G) (hp : 0 < p) (U B : Nat → G)
    (i : Nat) (hj : L ≤ j) :
    rows add (X p L U B) i j = rows add (Z p B) i (shift p j L) := by
  induction i generalizing j with
  | zero =>
    rw [rows, rows, X, if_neg (by omega)]
    exact congrArg B (shift_nonneg hp hj).symm
  | succ i ih =>
    rw [rows, rows, ih hj, ih (j := j+1) (by omega), shift_inc hp]

/-- Reversing the core interchanges the two parents at every induction step. -/
theorem rows_Y_center (A : Group G) (hp : 0 < p) (B V : Nat → G)
    (hk : R ≤ k) (hc : (i + j + k + 1) % p = (L + s + R) % p) :
    rows A.add (Y p s R B V) i k = rows A.add (Z p B) i (shift p j L) := by
  induction i generalizing j k with
  | zero =>
    rw [Nat.zero_add] at hc
    rw [rows, rows, Y, if_neg (by omega)]
    exact congrArg B (right_phase hp hk hc)
  | succ i ih =>
    have he₁ : (i + (j + 1) + k + 1) % p = (L + s + R) % p := by
      rw [show i + (j + 1) + k + 1 = i.succ + j + k + 1 by omega]
      exact hc
    have he₂ : (i + j + (k + 1) + 1) % p = (L + s + R) % p := by
      rw [show i + j + (k + 1) + 1 = i.succ + j + k + 1 by omega]
      exact hc
    rw [rows, rows, ih hk he₁, ih (by omega) he₂, shift_inc hp, A.comm]

/-- For k beyond the suffix the right extension cancels against the core. -/
theorem H_left (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hk : R ≤ k) (hc : (i + j + k + 1) % p = (L + s + R) % p) :
    H A p L s R U B V i j k = rows A.add (X p L U B) i j := by
  unfold H
  rw [rows_Y_center A hp B V hk hc, A.mix_cancel_right]

/-- For j beyond the prefix the left extension cancels against the core. -/
theorem H_right (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (s R i k : Nat) (hj : L ≤ j) :
    H A p L s R U B V i j k = rows A.add (Y p s R B V) i k := by
  unfold H
  rw [rows_X_center A.add hp U B i hj, A.mix_cancel_left]

/-- The internal value is the pure core on every compatible plane. -/
theorem H_center (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hj : L ≤ j) (hk : R ≤ k)
    (hc : (i + j + k + 1) % p = (L + s + R) % p) :
    H A p L s R U B V i j k = rows A.add (Z p B) i (j - L) := by
  rw [H_left A hp U B V hk hc, rows_X_center A.add hp U B i hj]
  exact rows_Z_congr A.add B i (shift_nonneg hp hj)

/-- Agreement on the three pieces of the top row. -/
theorem H_top (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hn : L + R ≤ n) (hc : n % p = (L + s + R) % p)
    (he : j + k + 1 = n) :
    H A p L s R U B V 0 j k = word p L R n U B V j := by
  by_cases hk : R ≤ k
  · have hh : (0 + j + k + 1) % p = (L + s + R) % p := by
      rw [Nat.zero_add, he, hc]
    rw [H_left A hp U B V hk hh, rows]
    simp only [X, word, if_pos (show j < n - R by omega)]
  · have hj : L ≤ j := by omega
    rw [H_right A hp U B V s R 0 k hj, rows]
    simp only [Y, word, if_pos (show k < R by omega),
      if_neg (show ¬ j < L by omega), if_neg (show ¬ j < n - R by omega)]
    congr 1
    omega

/-- This addition identity holds off the planes as well. -/
theorem H_step (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (L s R i j k : Nat) :
    H A p L s R U B V (i + 1) j k =
    A.add (H A p L s R U B V i (j + 1) k)
          (H A p L s R U B V i j (k + 1)) := by
  unfold H
  rw [rows, rows, rows, shift_inc hp,
    A.comm (rows A.add (X p L U B) i j) (rows A.add (X p L U B) i (j + 1)),
    A.comm (rows A.add (Z p B) i (shift p j L))
      (rows A.add (Z p B) i (shift p j L + 1)), A.mix_add]

/-- On the plane of side n, H is exactly the adjacent-sum triangle of word. -/
theorem H_triangle (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hn : L + R ≤ n) (hc : n % p = (L + s + R) % p)
    (he : i + j + k + 1 = n) :
    H A p L s R U B V i j k = rows A.add (word p L R n U B V) i j := by
  induction i generalizing j k with
  | zero =>
    rw [Nat.zero_add] at he
    rw [H_top A hp U B V hn hc he, rows]
  | succ i ih =>
    rw [H_step A hp, ih (j := j+1) (k := k) (by omega),
      ih (j := j) (k := k+1) (by omega), rows, A.comm]

/-- The row starts repeating at b. -/
def PeriodFrom (p b : Nat) (F : Nat → G) : Prop :=
  ∀ j, b ≤ j → F (j + p) = F j

/-- The finite test in the paper, with exactly b + p comparisons. -/
def Test (add : G → G → G) (p b h : Nat) (F : Nat → G) : Prop :=
  ∀ j, j < b + p → rows add F (h + p) j = rows add F h j

structure Tests (A : Group G) (p L s R h : Nat) (U B V : Nat → G) : Prop where
  tx : Test A.add p L h (X p L U B)
  ty : Test A.add p R h (Y p s R B V)
  tz : Test A.add p 0 h (Z p B)

theorem Z_period (p : Nat) (B : Nat → G) : PeriodFrom p 0 (Z p B) := by
  intro j _
  exact congrArg B (Nat.add_mod_right j p)

theorem X_period (p L : Nat) (U B : Nat → G) :
    PeriodFrom p L (X p L U B) := by
  intro j hj
  rw [X, X, if_neg (by omega), if_neg (by omega), Nat.sub_add_comm hj]
  exact Z_period p B _ (Nat.zero_le _)

theorem Y_period (p s R : Nat) (B V : Nat → G) :
    PeriodFrom p R (Y p s R B V) := by
  intro k hk
  rw [Y, Y, if_neg (by omega), if_neg (by omega)]
  rw [show k + p + 1 - R = (k + 1 - R) + p by omega]
  unfold shift
  rw [Nat.add_mod_right]

theorem rows_period (add : G → G → G) {F : Nat → G} {b : Nat}
    (hf : PeriodFrom p b F) (i : Nat) :
    PeriodFrom p b (rows add F i) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    intro j hj
    rw [rows, rows, ih j hj, show j + p + 1 = j + 1 + p by omega,
      ih (j + 1) (by omega)]

/-- Two eventually periodic rows agreeing in the initial b + p positions
agree on the whole half-line. -/
theorem extend_rows {F F' : Nat → G} {b : Nat} (hp : 0 < p)
    (hf : PeriodFrom p b F) (hf' : PeriodFrom p b F')
    (hinit : ∀ j, j < b+p → F j = F' j) : ∀ j, F j = F' j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hlt : j < b+p
    · exact hinit j hlt
    · have hge : b ≤ j-p := by omega
      calc
        F j = F (j-p+p) := by rw [Nat.sub_add_cancel (by omega : p ≤ j)]
        _ = F (j-p) := hf _ hge
        _ = F' (j-p) := ih (j-p) (by omega)
        _ = F' (j-p+p) := (hf' _ hge).symm
        _ = F' j := by rw [Nat.sub_add_cancel (by omega : p ≤ j)]

/-- The finite test implies vertical periodicity above row h at every column. -/
theorem test_vertical (add : G → G → G) {F : Nat → G} {b : Nat}
    (hp : 0 < p) (hf : PeriodFrom p b F) (ht : Test add p b h F)
    (hi : h ≤ i) (j : Nat) : rows add F (i + p) j = rows add F i j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  subst i
  clear hi
  induction d generalizing j with
  | zero =>
    exact extend_rows hp (rows_period add hf (h+p)) (rows_period add hf h) ht j
  | succ d ih =>
    rw [show h + d.succ + p = (h+d+p)+1 by omega, Nat.add_succ h d,
      rows, rows, ih j, ih (j+1)]

theorem H_period_i (A : Group G) (hp : 0 < p)
    (ht : Tests A p L s R h U B V) (i j k : Nat) (hi : h ≤ i) :
    H A p L s R U B V (i + p) j k = H A p L s R U B V i j k := by
  unfold H
  rw [test_vertical A.add hp (X_period p L U B) ht.tx hi,
    test_vertical A.add hp (Y_period p s R B V) ht.ty hi,
    test_vertical A.add hp (Z_period p B) ht.tz hi]

theorem H_period_j (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (s R i j k : Nat) (hj : L ≤ j) :
    H A p L s R U B V i (j+p) k = H A p L s R U B V i j k := by
  unfold H
  rw [rows_period A.add (X_period p L U B) i j hj, shift_inc hp,
    rows_period A.add (Z_period p B) i (shift p j L) (Nat.zero_le _)]

theorem H_period_k (A : Group G) (p : Nat) (U B V : Nat → G)
    (L s i j k : Nat) (hk : R ≤ k) :
    H A p L s R U B V i j (k+p) = H A p L s R U B V i j k := by
  unfold H
  rw [rows_period A.add (Y_period p s R B V) i k hk]

end Ends


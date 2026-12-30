import Std

/-!
A triangular array has one entry for each triple `i + j + k + 1 = n`.
The proofs below use natural numbers throughout, keeping positive and
negative terms of each difference on opposite sides of an equality.
-/

def lineSum : Nat → (Nat → Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, g => g 0 n + lineSum n (fun j k => g (j+1) k)

def triSum : Nat → (Nat → Nat → Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => lineSum (n+1) (f 0) + triSum n (fun i j k => f (i+1) j k)

theorem line_congr_on (n : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ j k, j+k+1=n → f j k = g j k) : lineSum n f = lineSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [lineSum, lineSum, h 0 n (by omega)]
    exact congrArg (fun z => g 0 n + z)
      (ih _ _ (fun j k hjk => h (j+1) k (by omega)))

theorem tri_congr_on (n : Nat) (f g : Nat → Nat → Nat → Nat)
    (h : ∀ i j k, i+j+k+1=n → f i j k = g i j k) : triSum n f = triSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [triSum, triSum, line_congr_on (n+1) (f 0) (g 0)
      (fun j k hjk => h 0 j k (by omega))]
    exact congrArg (fun z => lineSum (n+1) (g 0) + z)
      (ih _ _ (fun i j k hijk => h (i+1) j k (by omega)))

private theorem line_add (n : Nat) (f g : Nat → Nat → Nat) :
    lineSum n (fun j k => f j k + g j k) = lineSum n f + lineSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [lineSum, ih]
    ac_rfl

theorem tri_add (n : Nat) (f g : Nat → Nat → Nat → Nat) :
    triSum n (fun i j k => f i j k + g i j k) = triSum n f + triSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [triSum, line_add, ih]
    ac_rfl

private theorem line_zero (n : Nat) : lineSum n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lineSum, ih, Nat.zero_add]

/-- Shift the two coordinates of a line, extending by zero. -/
def padLine (b c : Nat) (f : Nat → Nat → Nat) (j k : Nat) : Nat :=
  if b ≤ j ∧ c ≤ k then f (j-b) (k-c) else 0

private theorem line_shift (n b c : Nat) (f : Nat → Nat → Nat) :
    lineSum n (padLine b c f) = lineSum (n-b-c) f := by
  induction n generalizing b f with
  | zero => simp [lineSum]
  | succ n ih =>
    cases b with
    | succ b =>
      have hz : padLine (b+1) c f 0 n = 0 := by simp [padLine]
      have hs : (fun j k => padLine (b+1) c f (j+1) k) = padLine b c f := by
        funext j k
        simp [padLine, Nat.succ_sub_succ_eq_sub]
      rw [lineSum, hz, Nat.zero_add, hs, ih, Nat.succ_sub_succ_eq_sub]
    | zero =>
      have hs : (fun j k => padLine 0 c f (j+1) k) =
          padLine 0 c (fun j k => f (j+1) k) := by
        funext j k
        simp [padLine]
      rw [lineSum, hs, ih]
      simp only [Nat.sub_zero]
      by_cases hc : c ≤ n
      · rw [show n+1-c = n-c+1 by omega, lineSum]
        simp [padLine, hc]
      · rw [show n+1-c = 0 by omega, show n-c = 0 by omega]
        simp [padLine, hc, lineSum]

/-- Shift a triangular array by `(a,b,c)`, extending by zero on each face. -/
def padTri (a b c : Nat) (f : Nat → Nat → Nat → Nat) (i j k : Nat) : Nat :=
  if a ≤ i then padLine b c (f (i-a)) j k else 0

theorem tri_shift (n a b c : Nat) (f : Nat → Nat → Nat → Nat) :
    triSum n (padTri a b c f) = triSum (n-a-b-c) f := by
  induction n generalizing a f with
  | zero => simp [triSum]
  | succ n ih =>
    cases a with
    | succ a =>
      have hz : padTri (a+1) b c f 0 = (fun _ _ => 0) := by
        funext j k
        simp [padTri]
      have hs : (fun i j k => padTri (a+1) b c f (i+1) j k) = padTri a b c f := by
        funext i j k
        simp [padTri, Nat.succ_sub_succ_eq_sub]
      rw [triSum, hz, line_zero, Nat.zero_add, hs, ih, Nat.succ_sub_succ_eq_sub]
    | zero =>
      have hz : padTri 0 b c f 0 = padLine b c (f 0) := by
        funext j k
        simp [padTri]
      have hs : (fun i j k => padTri 0 b c f (i+1) j k) =
          padTri 0 b c (fun i j k => f (i+1) j k) := by
        funext i j k
        simp [padTri]
      rw [triSum, hz, line_shift, hs, ih]
      simp only [Nat.sub_zero]
      by_cases h : b+c ≤ n
      · rw [show n+1-b-c = n-b-c+1 by omega, triSum]
      · rw [show n+1-b-c = 0 by omega, show n-b-c = 0 by omega]
        rfl

/--
On a sufficiently large triangle, some coordinate is at least `t+p`.
Pair the eight translates according to that coordinate. Each pair cancels
by periodicity, even when another coordinate lies in the zero extension.
-/
private theorem tri_periodic_third (t p : Nat) (f : Nat → Nat → Nat → Nat)
    (hi : ∀ i j k, t ≤ i → f (i+p) j k = f i j k)
    (hj : ∀ i j k, t ≤ j → f i (j+p) k = f i j k)
    (hk : ∀ i j k, t ≤ k → f i j (k+p) = f i j k)
    (n : Nat) (hn : 3*t ≤ n) :
    triSum (n+p+p+p) f + 3 * triSum (n+p) f =
      3 * triSum (n+p+p) f + triSum n f := by
  have hsum := tri_congr_on (n+p+p+p)
    (fun i j k => f i j k + padTri p p 0 f i j k +
      padTri p 0 p f i j k + padTri 0 p p f i j k)
    (fun i j k => padTri p 0 0 f i j k + padTri 0 p 0 f i j k +
      padTri 0 0 p f i j k + padTri p p p f i j k)
    (by
      intro i j k hijk
      have hlarge : t+p ≤ i ∨ t+p ≤ j ∨ t+p ≤ k := by omega
      rcases hlarge with h | h | h
      · have he : ∀ y z, f (i-p) y z = f i y z := by
          intro y z
          have eq := hi (i-p) y z (by omega)
          rw [Nat.sub_add_cancel (show p ≤ i by omega)] at eq
          exact eq.symm
        simp only [padTri, padLine, Nat.zero_le, Nat.sub_zero,
          show p ≤ i by omega, true_and, and_true, if_true, he]
      · have he : ∀ x z, f x (j-p) z = f x j z := by
          intro x z
          have eq := hj x (j-p) z (by omega)
          rw [Nat.sub_add_cancel (show p ≤ j by omega)] at eq
          exact eq.symm
        simp only [padTri, padLine, Nat.zero_le, Nat.sub_zero,
          show p ≤ j by omega, true_and, and_true, if_true, he]
        ac_rfl
      · have he : ∀ x y, f x y (k-p) = f x y k := by
          intro x y
          have eq := hk x y (k-p) (by omega)
          rw [Nat.sub_add_cancel (show p ≤ k by omega)] at eq
          exact eq.symm
        simp only [padTri, padLine, Nat.zero_le, Nat.sub_zero,
          show p ≤ k by omega, and_true, if_true, he]
        ac_rfl)
  simp only [tri_add, tri_shift, Nat.sub_zero, Nat.add_sub_cancel] at hsum
  omega

theorem tri_third (f : Nat → Nat → Nat → Nat)
    (hi : ∀ i j k, 32 ≤ i → f (i+96) j k = f i j k)
    (hj : ∀ i j k, 32 ≤ j → f i (j+96) k = f i j k)
    (hk : ∀ i j k, 32 ≤ k → f i j (k+96) = f i j k)
    (n : Nat) (hn : 96 ≤ n) :
    triSum (n+288) f + 3 * triSum (n+96) f = 3 * triSum (n+192) f + triSum n f := by
  simpa only [Nat.add_assoc] using tri_periodic_third 32 96 f hi hj hk n hn

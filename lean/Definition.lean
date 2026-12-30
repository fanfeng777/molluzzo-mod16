import Counting

/-!
A cell at depth `i` has `j` cells to its left and `k` to its right.
The equation `i+j+k+1 = n` also handles the empty triangle correctly.
The conditions on the array in `Balanced16` are local to this finite domain.
-/

/-- Number of occurrences of a residue among the cells of a triangle. -/
def occ (f : Nat → Nat → Nat → Nat) (a n : Nat) : Nat :=
  triSum n (fun i j k => if f i j k = a then 1 else 0)

/-- Existence of a Steinhaus triangle over ℤ/16ℤ with equal frequencies. -/
def Balanced16 (n : Nat) : Prop :=
  ∃ f : Nat → Nat → Nat → Nat,
    (∀ i j k, i+j+k+1 = n → f i j k < 16) ∧
    (∀ i j k, i+j+k+2 = n →
      f (i+1) j k = (f i (j+1) k + f i j (k+1)) % 16) ∧
    (∀ a b, a < 16 → b < 16 → occ f a n = occ f b n)

/-- Restrict a global array to the cells of side length `n`. -/
theorem balanced_of_global (f : Nat → Nat → Nat → Nat) (n : Nat)
    (bd : ∀ i j k, f i j k < 16)
    (recF : ∀ i j k, f (i+1) j k = (f i (j+1) k + f i j (k+1)) % 16)
    (eqF : ∀ a, a < 16 → occ f a n = occ f 0 n) : Balanced16 n := by
  exact ⟨f, fun i j k _ => bd i j k, fun i j k _ => recF i j k,
    fun a b ha hb => (eqF a ha).trans (eqF b hb).symm⟩

/- Double counting, using only the local range condition and equal frequencies. -/

private def sumResidues : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | r+1, g => sumResidues r g + g r

private theorem sumResidues_add (r : Nat) (g h : Nat → Nat) :
    sumResidues r (fun a => g a + h a) = sumResidues r g + sumResidues r h := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumResidues, ih]
    omega

private theorem sumResidues_delta (r v : Nat) :
    sumResidues r (fun a => if v = a then 1 else 0) = if v < r then 1 else 0 := by
  induction r with
  | zero => simp [sumResidues]
  | succ r ih =>
    rw [sumResidues, ih]
    split <;> split <;> split <;> omega

private theorem sumResidues_const (r c : Nat) (g : Nat → Nat)
    (h : ∀ a, a < r → g a = c) : sumResidues r g = r * c := by
  induction r with
  | zero => simp [sumResidues]
  | succ r ih =>
    rw [sumResidues, ih (fun a ha => h a (by omega)), h r (by omega), Nat.succ_mul]

private theorem line_frequencies (n : Nat) (g : Nat → Nat → Nat)
    (bd : ∀ j k, j+k+1 = n → g j k < 16) :
    sumResidues 16 (fun a => lineSum n (fun j k => if g j k = a then 1 else 0)) = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun j k => g (j+1) k) (fun j k hjk => bd (j+1) k (by omega))
    simp only [lineSum]
    rw [sumResidues_add, sumResidues_delta, if_pos (bd 0 n (by omega)), tail]
    omega

/-- Summing all frequencies counts each cell once. Doubling avoids division. -/
private theorem triangle_frequencies (n : Nat) (f : Nat → Nat → Nat → Nat)
    (bd : ∀ i j k, i+j+k+1 = n → f i j k < 16) :
    2 * sumResidues 16 (fun a => occ f a n) = n * (n+1) := by
  unfold occ
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have head := line_frequencies (n+1) (f 0) (fun j k hjk => bd 0 j k (by omega))
    have tail := ih (fun i j k => f (i+1) j k)
      (fun i j k hijk => bd (i+1) j k (by omega))
    simp only [triSum]
    rw [sumResidues_add, head, Nat.mul_add, tail]
    rw [Nat.mul_succ (n+1) (n+1), Nat.succ_mul n (n+1)]
    omega

/-- Every residue in a balanced triangle has exactly the prescribed frequency. -/
theorem balanced_frequency (n : Nat) (f : Nat → Nat → Nat → Nat)
    (bd : ∀ i j k, i+j+k+1 = n → f i j k < 16)
    (eqF : ∀ a b, a < 16 → b < 16 → occ f a n = occ f b n)
    (a : Nat) (ha : a < 16) : 32 * occ f a n = n * (n+1) := by
  have h := triangle_frequencies n f bd
  rw [sumResidues_const 16 (occ f a n) _ (fun b hb => eqF b a hb ha),
    ← Nat.mul_assoc] at h
  exact h

/-- Necessity follows from total size and an exhaustive check modulo 32. -/
theorem balanced_necessary (n : Nat) (hb : Balanced16 n) :
    n % 32 = 0 ∨ n % 32 = 31 := by
  obtain ⟨f, bd, _, eqF⟩ := hb
  have h := balanced_frequency n f bd eqF 0 (by decide)
  have hm : n * (n+1) % 32 = 0 := by omega
  rw [Nat.mul_mod, Nat.add_mod n 1 32] at hm
  have test : ∀ r : Fin 32, (r.val * ((r.val+1) % 32)) % 32 = 0 →
      r.val = 0 ∨ r.val = 31 := by decide
  exact test ⟨n % 32, Nat.mod_lt _ (by decide)⟩ hm

/- Recover the usual formulation in terms of a finite top row. -/

/-- Starting from an exact word of length `n`, form successive rows by adding
adjacent entries modulo 16. Zero padding at the right is immaterial on the
triangle, as witnessed by `balanced_iff_topRow`. -/
def iteratedSums16 {n : Nat} (u : Fin n → Fin 16) : Nat → Nat → Nat
  | 0, j => if h : j < n then (u ⟨j, h⟩).val else 0
  | i+1, j => (iteratedSums16 u i j + iteratedSums16 u i (j+1)) % 16

private theorem iteratedSums16_lt {n : Nat} (u : Fin n → Fin 16) (i j : Nat) :
    iteratedSums16 u i j < 16 := by
  cases i with
  | zero =>
    rw [iteratedSums16]
    split
    · exact (u _).isLt
    · decide
  | succ i =>
    rw [iteratedSums16]
    exact Nat.mod_lt _ (by decide)

/-- A locally valid triangle agrees with the one determined by its top row. -/
theorem from_topRow (n : Nat) (f : Nat → Nat → Nat → Nat)
    (bd : ∀ i j k, i+j+k+1 = n → f i j k < 16)
    (recF : ∀ i j k, i+j+k+2 = n →
      f (i+1) j k = (f i (j+1) k + f i j (k+1)) % 16) :
    ∃ u : Fin n → Fin 16, ∀ i j k, i+j+k+1 = n → f i j k = iteratedSums16 u i j := by
  let u : Fin n → Fin 16 := fun j =>
    ⟨f 0 j.val (n-1-j.val), bd 0 j.val (n-1-j.val) (by omega)⟩
  refine ⟨u, ?_⟩
  intro i
  induction i with
  | zero =>
    intro j k h
    rw [iteratedSums16, dif_pos (show j < n by omega)]
    change f 0 j k = f 0 j (n-1-j)
    rw [show n-1-j = k by omega]
  | succ i ih =>
    intro j k h
    rw [recF i j k (by omega), ih (j+1) k (by omega), ih j (k+1) (by omega),
      iteratedSums16, Nat.add_comm (iteratedSums16 u i (j+1))]

/-- Equivalence to the existence of a balanced word of length exactly `n`. -/
theorem balanced_iff_topRow (n : Nat) :
    Balanced16 n ↔ ∃ u : Fin n → Fin 16, ∀ a b, a < 16 → b < 16 →
      occ (fun i j _ => iteratedSums16 u i j) a n =
        occ (fun i j _ => iteratedSums16 u i j) b n := by
  constructor
  · rintro ⟨f, bd, recF, eqF⟩
    obtain ⟨u, hu⟩ := from_topRow n f bd recF
    have ho (a : Nat) : occ f a n = occ (fun i j _ => iteratedSums16 u i j) a n := by
      apply tri_congr_on
      intro i j k h
      rw [hu i j k h]
    refine ⟨u, ?_⟩
    intro a b ha hb
    rw [← ho, ← ho, eqF a b ha hb]
  · rintro ⟨u, hu⟩
    refine balanced_of_global (fun i j _ => iteratedSums16 u i j) n
      (fun i j _ => iteratedSums16_lt u i j) ?_ (fun a ha => hu a 0 ha (by decide))
    intro i j k
    change iteratedSums16 u (i+1) j =
      (iteratedSums16 u i (j+1) + iteratedSums16 u i j) % 16
    rw [iteratedSums16, Nat.add_comm (iteratedSums16 u i j)]

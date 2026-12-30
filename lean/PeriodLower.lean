import Definition

/-!
Lower bound for a common period of an infinite adjacent-sum array.
The horizontal and vertical thresholds may be any nonnegative integer.
All arguments apply also to a progression starting at the empty triangle.
-/

/-- One progression of balanced initial triangles and two periodicity identities. -/
def Common16 (p d : Nat) : Prop :=
  0 < p ∧ ∃ A : Nat → Nat → Nat,
    (∀ i j, A i j < 16) ∧
    (∀ i j, A (i+1) j = (A i j + A i (j+1)) % 16) ∧
    (∀ i j, d ≤ i → A (i+p) j = A i j) ∧
    (∀ i j, d ≤ j → A i (j+p) = A i j) ∧
    ∃ b : Nat, ∀ t a, a < 16 →
      occ (fun i j _ => A i j) a (b+p*t) = occ (fun i j _ => A i j) 0 (b+p*t)

/-- The first three admissible lengths already force divisibility by 32. -/
theorem common16_dvd (p d : Nat) (h : Common16 p d) : 32 ∣ p := by
  obtain ⟨_, A, bd, recA, _, _, b, eqA⟩ := h
  have step (t : Nat) : (b+p*t) % 32 = 0 ∨ (b+p*t) % 32 = 31 := by
    apply balanced_necessary
    exact balanced_of_global (fun i j _ => A i j) (b+p*t)
      (fun i j _ => bd i j)
      (fun i j _ => by simpa only [Nat.add_comm] using recA i j)
      (eqA t)
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_two] at h0 h1 h2
  omega

/- Repeated squaring of the recurrence modulo two. -/

private def parityShift (A : Nat → Nat → Nat) (r : Nat) : Prop :=
  ∀ i j, A (i+r) j % 2 = (A i j + A i (j+r)) % 2

private theorem parity_double {A : Nat → Nat → Nat} {r : Nat}
    (hr : parityShift A r) : parityShift A (r+r) := by
  intro i j
  have h1 := hr (i+r) j
  have h2 := hr i j
  have h3 := hr i (j+r)
  rw [← Nat.add_assoc i r r, ← Nat.add_assoc j r r]
  omega

theorem even_interior (A : Nat → Nat → Nat) (p d : Nat)
    (recA : ∀ i j, A (i+1) j = (A i j + A i (j+1)) % 16)
    (perI : ∀ i j, d ≤ i → A (i+p) j = A i j)
    (perJ : ∀ i j, d ≤ j → A i (j+p) = A i j)
    (hp : p = 32 ∨ p = 64) (i j : Nat) (hi : d ≤ i) (hj : d ≤ j) :
    A i j % 2 = 0 := by
  have h1 : parityShift A 1 := by
    intro x y
    rw [recA x y]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have h32 : parityShift A 32 :=
    parity_double (parity_double (parity_double (parity_double (parity_double h1))))
  have h : parityShift A p := by
    rcases hp with rfl | rfl
    · exact h32
    · exact parity_double h32
  have hij := h i j
  rw [perI i j hi, perJ i j hj] at hij
  omega

/- An indicator supported on the first d rows or the first e columns
has sum at most (d+e)n. The two strips may overlap. -/

private theorem line_le_length (n : Nat) (g : Nat → Nat → Nat)
    (bd : ∀ j k, g j k ≤ 1) : lineSum n g ≤ n := by
  induction n generalizing g with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have head := bd 0 n
    have tail := ih (fun j k => g (j+1) k) (fun j => bd (j+1))
    rw [lineSum]
    omega

private theorem line_le_edge (n e : Nat) (g : Nat → Nat → Nat)
    (bd : ∀ j k, g j k ≤ 1) (hz : ∀ j k, e ≤ j → g j k = 0) :
    lineSum n g ≤ e := by
  induction n generalizing e g with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have tail := ih (e-1) (fun j k => g (j+1) k) (fun j => bd (j+1))
      (fun j k hj => hz (j+1) k (by omega))
    rw [lineSum]
    by_cases he : e = 0
    · rw [hz 0 n (by omega)]
      omega
    · have head := bd 0 n
      omega

private theorem triangle_le_edges (n d e : Nat) (f : Nat → Nat → Nat → Nat)
    (bd : ∀ i j k, f i j k ≤ 1) (hz : ∀ i j k, d ≤ i → e ≤ j → f i j k = 0) :
    triSum n f ≤ (d+e)*n := by
  induction n generalizing d f with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (d-1) (fun i j k => f (i+1) j k) (fun i => bd (i+1))
      (fun i j k hi hj => hz (i+1) j k (by omega) hj)
    rw [triSum]
    cases d with
    | zero =>
      have head := line_le_edge (n+1) e (f 0) (bd 0)
        (fun j k hj => hz 0 j k (by omega) hj)
      simp only [Nat.zero_sub, Nat.zero_add, Nat.mul_succ] at tail ⊢
      omega
    | succ d =>
      have head := line_le_length (n+1) (f 0) (bd 0)
      simp only [Nat.succ_sub_one, Nat.succ_add, Nat.mul_succ, Nat.succ_mul] at tail ⊢
      omega

/-- Number of odd entries in the initial triangle of side n. -/
def oddCells16 (A : Nat → Nat → Nat) (n : Nat) : Nat :=
  triSum n (fun i j _ => A i j % 2)

theorem oddCells16_le (A : Nat → Nat → Nat) (n d : Nat)
    (he : ∀ i j, d ≤ i → d ≤ j → A i j % 2 = 0) :
    oddCells16 A n ≤ 2*d*n := by
  rw [Nat.two_mul]
  exact triangle_le_edges n d d (fun i j _ => A i j % 2)
    (fun i j _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (fun i j _ => he i j)

/- Add the eight frequencies of the odd residues. -/

private def oddPrefix (m v : Nat) : Nat := if v < 2*m then v % 2 else 0

private theorem oddPrefix_succ (m v : Nat) :
    oddPrefix (m+1) v = oddPrefix m v + if v = 2*m+1 then 1 else 0 := by
  unfold oddPrefix
  split <;> split <;> split <;> omega

private theorem oddPrefix_count (f : Nat → Nat → Nat → Nat) (n : Nat)
    (eqF : ∀ a, a < 16 → occ f a n = occ f 0 n) (m : Nat) (hm : m ≤ 8) :
    triSum n (fun i j k => oddPrefix m (f i j k)) = m * occ f 0 n := by
  induction m with
  | zero =>
    have hz := tri_add n (fun _ _ _ => 0) (fun _ _ _ => 0)
    simp only [oddPrefix, Nat.mul_zero, Nat.not_lt_zero, if_false,
      Nat.zero_mul, Nat.zero_add] at hz ⊢
    omega
  | succ m ih =>
    simp only [oddPrefix_succ]
    rw [tri_add, ih (by omega)]
    change m * occ f 0 n + occ f (2*m+1) n = _
    rw [eqF (2*m+1) (by omega), Nat.succ_mul m]

/-- Balance forces exactly n(n+1)/4 odd entries. -/
theorem oddCells16_balanced (A : Nat → Nat → Nat) (n : Nat)
    (bd : ∀ i j, A i j < 16)
    (eqA : ∀ a, a < 16 → occ (fun i j _ => A i j) a n = occ (fun i j _ => A i j) 0 n) :
    4 * oddCells16 A n = n*(n+1) := by
  have hodd := oddPrefix_count (fun i j _ => A i j) n eqA 8 (by decide)
  have hv (i j : Nat) : oddPrefix 8 (A i j) = A i j % 2 := if_pos (bd i j)
  simp only [hv] at hodd
  have hfreq := balanced_frequency n (fun i j _ => A i j)
    (fun i j _ _ => bd i j) (fun a b ha hb => (eqA a ha).trans (eqA b hb).symm)
    0 (by decide)
  unfold oddCells16
  rw [hodd, ← Nat.mul_assoc]
  exact hfreq

/-- No positive common period below 96 can support such a progression. -/
theorem common16_lower (p d : Nat) (h : Common16 p d) : 96 ≤ p := by
  have hdvd := common16_dvd p d h
  obtain ⟨hp, A, bd, recA, perI, perJ, b, eqA⟩ := h
  by_cases hp96 : 96 ≤ p
  · exact hp96
  have hpowers : p = 32 ∨ p = 64 := by omega
  have he := even_interior A p d recA perI perJ hpowers
  let t := 8*d + 1
  let n := b + p*t
  have hn : 8*d < n := by
    have ht := Nat.le_mul_of_pos_left t hp
    omega
  have upper := oddCells16_le A n d he
  have exactCount := oddCells16_balanced A n bd (eqA t)
  have lower : 4 * (2*d*n) < n*(n+1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n (n+1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

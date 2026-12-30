import Records

open Codes

/-- Molluzzo's problem for the modulus 16, in both directions. -/
theorem molluzzo16 (n : Nat) (hn : 0 < n) :
    Balanced16 n ↔ n % 32 = 0 ∨ n % 32 = 31 := by
  constructor
  · exact balanced_necessary n
  intro h
  have cases : n = 31 + 96*((n-1)/96) ∨
      n = 32 + 96*((n-1)/96) ∨
      n = 63 + 96*((n-1)/96) ∨
      n = 64 + 96*((n-1)/96) ∨
      n = 95 + 96*((n-1)/96) ∨
      n = 96 + 96*((n-1)/96) := by omega
  rcases cases with h31 | h32 | h63 | h64 | h95 | h96
  · rw [h31]
    exact c31.balanced valid31 _
  · rw [h32]
    exact c32.balanced valid32 _
  · rw [h63]
    exact c63.balanced valid63 _
  · rw [h64]
    exact c64.balanced valid64 _
  · rw [h95]
    exact c95.balanced valid95 _
  · rw [h96]
    exact c96.balanced valid96 _

/-- The same result using a finite top row and ordinary adjacent sums. -/
theorem molluzzo16_topRow (n : Nat) (hn : 0 < n) :
    (∃ u : Fin n → Fin 16, ∀ a b, a < 16 → b < 16 →
      occ (fun i j _ => iteratedSums16 u i j) a n =
      occ (fun i j _ => iteratedSums16 u i j) b n) ↔
    n % 32 = 0 ∨ n % 32 = 31 :=
  (balanced_iff_topRow n).symm.trans (molluzzo16 n hn)


/-- The least period for at least one balanced progression with a given
bound on both delays. Starting length is unrestricted. -/
def Least16 (d p : Nat) : Prop := Common16 p d ∧ ∀ q, Common16 q d → p ≤ q

theorem period96 (d : Nat) (hd : 4 ≤ d) : Least16 d 96 := by
  exact ⟨c96.common valid96 rfl d (Nat.zero_le _) hd, fun p hp => common16_lower p d hp⟩

theorem period192_upper (d : Nat) : Common16 192 d :=
  c192.common valid192 rfl d (Nat.zero_le _) (Nat.zero_le _)

#print axioms molluzzo16
#print axioms molluzzo16_topRow
#print axioms period96
#print axioms period192_upper


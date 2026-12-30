import Results

/-!
The divisibility formulation, unique progression index and exact finite
output of the construction. The last two results compare the numerical
ranges appearing in the introduction. They do not claim priority.
-/
open Codes

theorem admissible16 (n : Nat) :
    16 ∣ (n*(n+1)/2) ↔ n%32 = 0 ∨ n%32 = 31 := by
  have pair : ∀ r : Fin 32, r.val * ((r.val+1)%32) % 32 = 0 ↔
      r.val = 0 ∨ r.val = 31 := by decide +kernel
  have even : n*(n+1)%2=0 := by
    rw [Nat.mul_mod, Nat.add_mod n 1 2]
    have small : ∀ r : Fin 2, (r.val*((r.val+1)%2))%2=0 := by decide +kernel
    exact small ⟨n%2,by omega⟩
  have eq : 16 ∣ (n*(n+1)/2) ↔ n*(n+1)%32 = 0 := by omega
  rw [eq, Nat.mul_mod, Nat.add_mod n 1 32]
  exact pair ⟨n%32,by omega⟩

theorem molluzzo16_divisibility (n : Nat) (hn : 0<n) :
    Balanced16 n ↔ 16 ∣ (n*(n+1)/2) :=
  (molluzzo16 n hn).trans (admissible16 n).symm

namespace Explicit16

def Base (r : Nat) : Prop :=
  r=31 ∨ r=32 ∨ r=63 ∨ r=64 ∨ r=95 ∨ r=96

def seed (n : Nat) := (n-1)%96+1
def index96 (n : Nat) := (n-1)/96

theorem unique_index (n : Nat) (hn : 0<n) (ha : 16 ∣ (n*(n+1)/2)) :
    Base (seed n) ∧ n=seed n+96*index96 n ∧
    ∀ r t, Base r → n=r+96*t → r=seed n ∧ t=index96 n := by
  rw [admissible16] at ha
  unfold Base seed index96
  refine ⟨by omega, by omega, ?_⟩
  intro r t hr ht
  omega

def record : Nat → Record16
  | 31 => c31
  | 32 => c32
  | 63 => c63
  | 64 => c64
  | 95 => c95
  | _ => c96

theorem chosen (r : Nat) (hr : Base r) :
    (record r).Valid ∧ (record r).r = r ∧ (record r).p = 96 := by
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨valid31,rfl,rfl⟩
  · exact ⟨valid32,rfl,rfl⟩
  · exact ⟨valid63,rfl,rfl⟩
  · exact ⟨valid64,rfl,rfl⟩
  · exact ⟨valid95,rfl,rfl⟩
  · exact ⟨valid96,rfl,rfl⟩

def top (n : Nat) : Fin n → Fin 16 := fun j => (record (seed n)).top n j.val

theorem grid_finite (n : Nat) (F : Word) (i j : Nat) (h : i+j<n) :
    iteratedSums16 (n:=n) (fun x => F x.val) i j = grid F i j := by
  induction i generalizing j with
  | zero =>
    rw [iteratedSums16, dif_pos (show j<n by omega)]
    rfl
  | succ i ih =>
    rw [iteratedSums16, grid_rec _ i, ih j (by omega), ih (j+1) (by omega)]

/-- No existential choice of a word. The exact top row returned by the
six-record rule works for every admissible positive length. -/
theorem frequency (n : Nat) (hn : 0<n) (ha : 16 ∣ (n*(n+1)/2)) (a : Nat) (ha' : a<16) :
    32 * occ (fun i j _ => iteratedSums16 (top n) i j) a n = n*(n+1) := by
  obtain ⟨hr,he,_⟩ := unique_index n hn ha
  obtain ⟨v,er,ep⟩ := chosen _ hr
  have e := record_frequency _ v (index96 n) a ha'
  rw [er,ep,← he] at e
  have same : occ (fun i j _ => iteratedSums16 (top n) i j) a n =
      (record (seed n)).freq n a := by
    apply tri_congr_on
    intro i j k hij
    change (if iteratedSums16 (top n) i j = a then 1 else 0) =
      (if grid ((record (seed n)).top n) i j = a then 1 else 0)
    unfold top
    rw [grid_finite _ _ _ _ (by omega)]
  rw [same,e]
  have hm := (admissible16 n).mp ha
  have hz : n*(n+1)%32=0 := by
    rw [Nat.mul_mod, Nat.add_mod n 1 32]
    rcases hm with m|m <;> rw [m] <;> decide
  omega

/-- The condition min(m,n) ≤ 15 never covers a positive admissible n
when m = 16. -/
theorem beyond_small_range (n : Nat) (hn : 0<n) (ha : 16 ∣ (n*(n+1)/2)) :
    31 ≤ n ∧ 15 < min 16 n := by
  rw [admissible16] at ha
  omega

/-- An unbounded progression of admissible sides outside the multiples of 192. -/
theorem outside_multiples (t : Nat) :
    Balanced16 (31+96*t) ∧ ¬192 ∣ (31+96*t) :=
  ⟨c31.balanced valid31 t, by omega⟩

end Explicit16

namespace Earlier
/-- Equal frequencies modulo eight at all lengths obtained by deleting
a multiple of sixteen entries, including the original length. -/
def Strong8 (F : Word) (n : Nat) : Prop :=
  ∀ t, 16*t ≤ n → ∀ a b, a<8 → b<8 →
    occ (fun i j _ => mod8grid F i j) a (n-16*t) =
    occ (fun i j _ => mod8grid F i j) b (n-16*t)

theorem not_strong8 : ¬Strong8 (c31.top 31) 31 :=
  fun h => not_strong (h 1 (by decide) 0 1 (by decide) (by decide))

end Earlier

#print axioms Explicit16.frequency
#print axioms Earlier.not_strong8

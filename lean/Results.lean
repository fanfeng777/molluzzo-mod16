import Reductions
import Molluzzo16
import ShortDelay

open Codes Ends

/-- Minimum over all arrays and all starting sides, including b = 0. -/
theorem least_period16 (d p : Nat) :
    Least16 d p ↔ p = if d ≤ 3 then 192 else 96 := by
  have ex : Least16 d (if d ≤ 3 then 192 else 96) := by
    split
    · rename_i hd
      exact ⟨period192_upper d, fun q hq => short_lower q d hd hq⟩
    · exact period96 d (by omega)
  constructor
  · intro h
    exact Nat.le_antisymm (h.2 _ ex.1) (ex.2 _ h.1)
  · intro h
    rw [h]
    exact ex

/-- The actual number of copies of every residue in the certified words. -/
theorem record_frequency (c : Record16) (v : c.Valid) (t a : Nat) (ha : a < 16) :
    c.freq (c.r+c.p*t) a = (c.r+c.p*t)*(c.r+c.p*t+1)/32 := by
  let n := c.r+c.p*t
  let F := c.top n
  have hh : 32 * c.freq n a = n * (n+1) :=
    balanced_frequency n (fun i j _ => grid F i j)
      (fun i j _ _ => (rows group16.add F i j).isLt)
      (fun x y hx hy => (c.along v t x hx).trans (c.along v t y hy).symm) a ha
  change c.freq n a = n*(n+1)/32
  omega

theorem two_lifts (m x y : Nat) (hx : x < m) (hy : y < 2*m) :
    y % m = x ↔ y=x ∨ y=x+m := by
  by_cases h : y<m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ y), Nat.mod_eq_of_lt (by omega : y-m<m)]
    omega

namespace Earlier
def mod8grid (F : Word) :=
  rows (fun x y : Nat => (x+y)%8) (fun j => (F j).val%8)

theorem reduce8 (F : Word) (i j : Nat) : mod8grid F i j = grid F i j % 8 := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    change (mod8grid F i j + mod8grid F i (j+1))%8 = _
    rw [ih,ih,grid_rec _ i]
    omega

theorem occ8 (F : Word) (n a : Nat) (ha : a<8) (hn : n<65535) :
    occ (fun i j _ => mod8grid F i j) a n = tri F n a + tri F n (a+8) := by
  rw [tri_sound _ _ _ (by omega) hn, tri_sound _ _ _ (by omega) hn]
  unfold occ
  rw [← tri_add]
  apply tri_congr_on
  intro i j k _
  simp only [reduce8]
  have bound : grid F i j < 16 := (rows group16.add F i j).isLt
  split <;> split <;> split <;> omega

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def first15 (a : Nat) := occ (fun i j _ => mod8grid (c31.top 31) i j) a 15
def histogram8 := [15,18,18,13,15,12,12,17]

theorem truncation (a : Nat) (ha : a < 8) : first15 a = histogram8.getD a 0 := by
  have vals : ∀ b : Fin 8,
      tri (c31.top 31) 15 b.val + tri (c31.top 31) 15 (b.val+8) = histogram8.getD b.val 0 := by
    decide +kernel
  exact (occ8 _ _ _ ha (by decide)).trans (vals ⟨a,ha⟩)

theorem not_strong : first15 0 ≠ first15 1 := by
  rw [truncation 0 (by decide),truncation 1 (by decide)]
  decide

/-- Lin, Table S15, with q = 0 for the modulus 16. -/
def s15 (j : Nat) : Nat :=
  let b : List Int := [0,4,7,7,6,1,6,6,4,2,-4,-3,1,8,-4,-6,-2,-8,-3,-2,-9,-9,0,-2]
  let u : List Int := [-2,4,-2]
  ((b.getD (j%24) 0 + (j/24 : Nat) * u.getD (j%3) 0) % 16).toNat

theorem s15_match (j : Nat) (hj : j<192) : (c192.B j).val = s15 j := by
  have v : ∀ i : Fin 192, (c192.B i.val).val = s15 i.val := by decide +kernel
  exact v ⟨j,hj⟩

end Earlier
#print axioms least_period16
#print axioms record_frequency
#print axioms Earlier.truncation
#print axioms Earlier.s15_match


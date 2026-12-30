import Conclusions
import Summation
import PrefixRelation

/-!
Endpoint audit. The displayed table is an additional explicit target.
The last two columns below also check the two further lengths used in
an earlier independent verification.
-/
open Codes
namespace Tables16

def matchesRow (c : Record16) (r L R h s tests n0 n1 n2 n3 : Nat) : Prop :=
  c.r=r ∧ c.p=96 ∧ c.L=L ∧ c.R=R ∧ c.h=h ∧ c.s=s ∧ 3*c.p+c.L+c.R=tests ∧
  (∀ a, a < 16 → c.blockFreq a=576 ∧ c.freq r a=n0 ∧ c.freq (r+96) a=n1 ∧
      c.freq (r+192) a=n2 ∧ c.freq (r+288) a=n3)

theorem row (c : Record16) (v : c.Valid) (r L R h s tests n0 n1 n2 n3 : Nat)
    (dim : c.r=r ∧ c.p=96 ∧ c.L=L ∧ c.R=R ∧ c.h=h ∧ c.s=s ∧ 3*c.p+c.L+c.R=tests)
    (ar : r*(r+1)/32=n0 ∧ (r+96)*(r+96+1)/32=n1 ∧
      (r+192)*(r+192+1)/32=n2 ∧ (r+288)*(r+288+1)/32=n3) :
    matchesRow c r L R h s tests n0 n1 n2 n3 := by
  obtain ⟨hr,hp,hL,hR,hh,hs,hc⟩ := dim
  refine ⟨hr,hp,hL,hR,hh,hs,hc,?_⟩
  intro a ha
  have e (t : Nat) := record_frequency c v t a ha
  simp only [hr,hp] at e
  exact ⟨by rw [v.tile a ha,hp],
    (e 0).trans ar.1,(e 1).trans ar.2.1,(e 2).trans ar.2.2.1,(e 3).trans ar.2.2.2⟩

theorem all_rows :
    matchesRow c31 31 16 0 16 15 304 31 508 1561 3190 ∧
    matchesRow c32 32 16 0 16 16 304 33 516 1575 3210 ∧
    matchesRow c63 63 28 4 32 31 320 126 795 2040 3861 ∧
    matchesRow c64 64 19 13 32 32 320 130 805 2056 3883 ∧
    matchesRow c95 95 4 0 0 91 292 285 1146 2583 4596 ∧
    matchesRow c96 96 4 0 0 92 292 291 1158 2601 4620 :=
  ⟨row c31 valid31 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel),
   row c32 valid32 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel),
   row c63 valid63 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel),
   row c64 valid64 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel),
   row c95 valid95 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel),
   row c96 valid96 _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)⟩

theorem total_checks :
    ([c31,c32,c63,c64,c95,c96].map (fun c => 3*c.p+c.L+c.R)).sum = 1832 := by
  decide +kernel

end Tables16

-- Require the statement phrased solely in terms of a finite top row.
example (n : Nat) (hn : 0<n) :
    (∃ u : Fin n → Fin 16, ∀ a b, a < 16 → b < 16 →
      occ (fun i j _ => iteratedSums16 u i j) a n =
      occ (fun i j _ => iteratedSums16 u i j) b n) ↔
    n % 32 = 0 ∨ n % 32 = 31 :=
  molluzzo16_topRow n hn

example : Balanced16 31 := (molluzzo16 31 (by decide)).mpr (by decide)
example : Balanced16 64 := (molluzzo16 64 (by decide)).mpr (by decide)
example : ¬ Balanced16 30 := by rw [molluzzo16 30 (by decide)]; decide

#check molluzzo16_topRow
#check least_period16
#print axioms molluzzo16_topRow
#print axioms least_period16
#print axioms Tables16.all_rows
#print axioms tri_third
#print axioms Ends.progression
#print axioms Ends.prefix_split
#print axioms Representative.plane_partition
#print axioms Representative.lifts_second
#print axioms Representative.unique_last
#print axioms Earlier.mod4_63
#print axioms Earlier.mod2_96
#print axioms Earlier.not_strong
#print axioms Earlier.s15_match
#print axioms Codes.cert31
#print axioms Codes.cert32
#print axioms Codes.cert63
#print axioms Codes.cert64
#print axioms Codes.cert95
#print axioms Codes.cert96
#print axioms Codes.cert192
#check Explicit16.frequency
#print axioms molluzzo16_divisibility
#print axioms Explicit16.unique_index
#print axioms Explicit16.frequency
#print axioms Earlier.not_strong8
#print axioms Explicit16.beyond_small_range
#print axioms Explicit16.outside_multiples
#print axioms Representative.by_representatives
#print axioms Ends.count_by_representatives
#print axioms Ends.count_second
#print axioms Ends.formula
#print axioms Tables16.total_checks
#print axioms ShortDelay16.short_dvd
#print axioms short_lower

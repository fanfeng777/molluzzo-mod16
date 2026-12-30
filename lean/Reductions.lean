import Records

/-! Comparison with earlier patterns for every parameter, not just samples.
The constants here are the word data in the references cited in the paper. -/
namespace Earlier
open Ends Codes
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def comparePrefix (c : Record16) (m b : Nat) (w : Nat → Nat) : Bool :=
  (List.range (b+96)).all (fun j => (c.left j).val % m == w j) &&
  (List.range c.R).all (fun k => (c.V k).val % m == w (c.r-c.R+k))

theorem reduction (c : Record16) (m b : Nat) (w : Nat → Nat)
    (hp : c.p=96) (hl : c.L ≤ b) (hs : b+c.R ≤ c.r)
    (hw : PeriodFrom 96 b w) (ok : comparePrefix c m b w = true)
    (t j : Nat) (hj : j < c.r+96*t) :
    (c.top (c.r+96*t) j).val % m = w j := by
  simp only [comparePrefix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at ok
  have hper : PeriodFrom 96 b (fun i => (c.left i).val % m) := by
    intro i hi
    have e : c.left (i+96) = c.left i := by
      rw [← hp]
      exact X_period _ _ _ _ _ (by omega)
    exact congrArg (fun z : Letter => z.val % m) e
  have matchLeft : ∀ i, (c.left i).val % m = w i :=
    extend_rows (by decide : 0<96) hper hw ok.1
  have repeated (i : Nat) (h : b ≤ i) (q : Nat) : w (i+96*q) = w i := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hw _ (by omega), ih]
  by_cases he : j < c.r+96*t-c.R
  · simp only [Record16.top,word,if_pos he]
    exact matchLeft j
  · let k := j-(c.r+96*t-c.R)
    have hk : k<c.R := by dsimp [k]; omega
    have hlt : ¬j<c.L := by omega
    simp only [Record16.top,word,if_neg hlt,if_neg he]
    change (c.V k).val % m = w j
    rw [ok.2 k hk]
    exact (repeated (c.r-c.R+k) (by omega) t).symm.trans
      (congrArg w (show c.r-c.R+k+96*t=j by dsimp [k]; omega))

def pattern (d u v j : Nat) :=
  if j<d then (hexWord d u j).val else (hexWord 24 v ((j-d)%24)).val

theorem pattern_per (d u v b : Nat) (h : d ≤ b) : PeriodFrom 96 b (pattern d u v) := by
  intro j hj
  unfold pattern
  rw [if_neg (by omega),if_neg (by omega),show (j+96-d)%24=(j-d)%24 by omega]

def T3 := pattern 7 0x1200210 0x220101222032222103000210
def S1 := pattern 8 0x01220232 0x212113220030232311200232

theorem mod4_31 (t j : Nat) (hj : j < 31+96*t) :
    (c31.top (31+96*t) j).val % 4 = T3 j :=
  reduction c31 4 16 T3 rfl (by decide) (by decide)
    (pattern_per _ _ _ _ (by decide)) (by decide +kernel) t j hj

theorem mod4_32 (t j : Nat) (hj : j < 32+96*t) :
    (c32.top (32+96*t) j).val % 4 = S1 j :=
  reduction c32 4 16 S1 rfl (by decide) (by decide)
    (pattern_per _ _ _ _ (by decide)) (by decide +kernel) t j hj

theorem mod4_63 (t j : Nat) (hj : j < 63+96*t) :
    (c63.top (63+96*t) j).val % 4 = T3 j :=
  reduction c63 4 28 T3 rfl (by decide) (by decide)
    (pattern_per _ _ _ _ (by decide)) (by decide +kernel) t j hj

theorem mod4_64 (t j : Nat) (hj : j < 64+96*t) :
    (c64.top (64+96*t) j).val % 4 = S1 j :=
  reduction c64 4 19 S1 rfl (by decide) (by decide)
    (pattern_per _ _ _ _ (by decide)) (by decide +kernel) t j hj

/-- Reverse of a length-L ending followed by reversed 12-symbol blocks. -/
def revPat (L u v j : Nat) :=
  if j<L then (hexWord L v (L-1-j)).val
  else (hexWord 12 u (11-(j-L)%12)).val

theorem rev_per (L u v : Nat) : PeriodFrom 96 L (revPat L u v) := by
  intro j hj
  unfold revPat
  rw [if_neg (by omega),if_neg (by omega),show (j+96-L)%12=(j-L)%12 by omega]

def binary (L u v q j : Nat) :=
  if j<12*q then (hexWord 12 u (j%12)).val else (hexWord L v (j-12*q)).val

theorem rev_binary (L u v q j : Nat) (hj : j < L+12*q) :
    revPat L u v (L+12*q-1-j) = binary L u v q j := by
  unfold revPat binary
  by_cases he : j<12*q
  · rw [if_neg (by omega),if_pos he,show 11-(L+12*q-1-j-L)%12=j%12 by omega]
  · rw [if_pos (by omega),if_neg he,show L-1-(L+12*q-1-j)=j-12*q by omega]

theorem mod2_95 (t j : Nat) (hj : j<95+96*t) :
    (c95.top (95+96*t) (95+96*t-1-j)).val % 2 =
      binary 11 0x111000001110 0x11100001101 (7+8*t) j := by
  have e := reduction c95 2 11 (revPat 11 0x111000001110 0x11100001101)
    rfl (by decide) (by decide) (rev_per _ _ _) (by decide +kernel)
    t (95+96*t-1-j) (by change 95+96*t-1-j<95+96*t; omega)
  change (c95.top (95+96*t) (95+96*t-1-j)).val % 2 = _ at e
  rw [e, ← rev_binary (hj := by omega),
    show 11+12*(7+8*t)=95+96*t by omega]

theorem mod2_96 (t j : Nat) (hj : j<96+96*t) :
    (c96.top (96+96*t) (96+96*t-1-j)).val % 2 =
      binary 12 0x010100010100 0x010100011111 (7+8*t) j := by
  have e := reduction c96 2 12 (revPat 12 0x010100010100 0x010100011111)
    rfl (by decide) (by decide) (rev_per _ _ _) (by decide +kernel)
    t (96+96*t-1-j) (by change 96+96*t-1-j<96+96*t; omega)
  change (c96.top (96+96*t) (96+96*t-1-j)).val % 2 = _ at e
  rw [e, ← rev_binary (hj := by omega),
    show 12+12*(7+8*t)=96+96*t by omega]

end Earlier


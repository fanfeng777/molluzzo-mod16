import Checks
import EndCount
import PeriodLower

/-! The same tests that appear in the paper, now reduced by the kernel. -/
namespace Codes
open Ends Packed

structure Record16 where
  p : Nat
  r : Nat
  h : Nat
  L : Nat
  R : Nat
  u : Nat
  b : Nat
  v : Nat

namespace Record16
variable (c : Record16)

def U : Word := hexWord c.L c.u
def B : Word := hexWord c.p c.b
def V : Word := hexWord c.R c.v
def s := c.r - c.L - c.R
def top (n : Nat) := word c.p c.L c.R n c.U c.B c.V
def left := X c.p c.L c.U c.B
def right := Y c.p c.s c.R c.B c.V
def center := Z c.p c.B
def ind (a : Nat) (x : Letter) := if x.val = a then 1 else 0

def check : Bool :=
  decide (0 < c.p ∧ c.r + c.p < 65535 ∧ c.r = c.L + c.s + c.R ∧
    c.h + c.L + c.R ≤ c.r+1) &&
  verifyPeriod c.p c.L c.h c.left &&
  verifyPeriod c.p c.R c.h c.right &&
  verifyPeriod c.p 0 c.h c.center &&
  (List.range 16).all fun a =>
    tri (c.top c.r) c.r a == c.r*(c.r+1)/32 &&
    tri (c.top (c.r+c.p)) (c.r+c.p) a == (c.r+c.p)*(c.r+c.p+1)/32 &&
    square c.center c.h c.p a == c.p*c.p/16

def freq (n a : Nat) := C group16 c.p c.L c.R n c.U c.B c.V (ind a)
def blockFreq (a : Nat) := Q group16 c.p c.h c.B (ind a)

structure Valid : Prop where
  hp : 0 < c.p
  hr : c.r = c.L+c.s+c.R
  hs : c.h+c.L+c.R ≤ c.r+1
  periods : Tests group16 c.p c.L c.s c.R c.h c.U c.B c.V
  small : ∀ a, a < 16 → c.freq c.r a = c.r*(c.r+1)/32
  large : ∀ a, a < 16 → c.freq (c.r+c.p) a = (c.r+c.p)*(c.r+c.p+1)/32
  tile : ∀ a, a < 16 → c.blockFreq a = c.p*c.p/16

theorem valid (ok : c.check = true) : c.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨hp,hb,hr,hs⟩,hx⟩,hy⟩,hz⟩,freqs⟩
  refine ⟨hp,hr,hs,⟨period_sound _ _ _ _ hx,period_sound _ _ _ _ hy,
    period_sound _ _ _ _ hz⟩,?_,?_,?_⟩
  · intro a ha
    exact (tri_sound _ _ _ ha (show c.r < 65535 by omega)).symm.trans (freqs a ha).1.1
  · intro a ha
    exact (tri_sound _ _ _ ha hb).symm.trans (freqs a ha).1.2
  · intro a ha
    exact (square_sound _ _ _ _ (show c.p < 65535 by omega) ha).symm.trans (freqs a ha).2

theorem along (v : c.Valid) (t a : Nat) (ha : a < 16) :
    c.freq (c.r+c.p*t) a = c.freq (c.r+c.p*t) 0 := by
  exact progression group16 v.hp v.periods v.hr v.hs (ind a) (ind 0)
    ((v.small a ha).trans (v.small 0 (by decide)).symm)
    ((v.large a ha).trans (v.large 0 (by decide)).symm)
    ((v.tile a ha).trans (v.tile 0 (by decide)).symm) t

theorem balanced (v : c.Valid) (t : Nat) : Balanced16 (c.r+c.p*t) := by
  let F := c.top (c.r+c.p*t)
  exact balanced_of_global (fun i j _ => grid F i j) _
    (fun i j _ => (rows group16.add F i j).isLt)
    (fun i j _ => (grid_rec F i j).trans (by rw [Nat.add_comm])) (c.along v t)

theorem left_eq (hR : c.R = 0) (n i j : Nat) (hj : i+j<n) :
    grid c.left i j = grid (c.top n) i j := by
  induction i generalizing j with
  | zero =>
    simp only [grid,rows,left,top,word,X,hR,Nat.sub_zero,
      if_pos (show j < n by omega)]
  | succ i ih =>
    rw [grid_rec _ i, grid_rec (c.top n) i, ih j (by omega), ih (j+1) (by omega)]

theorem common (v : c.Valid) (hR : c.R = 0) (d : Nat)
    (hh : c.h ≤ d) (hl : c.L ≤ d) : Common16 c.p d := by
  refine ⟨v.hp,grid c.left,(fun i j => (rows group16.add c.left i j).isLt),
    grid_rec _,?_,?_,c.r,?_⟩
  · intro i j hi
    exact congrArg Fin.val (test_vertical group16.add v.hp
      (X_period c.p c.L c.U c.B) v.periods.tx (show c.h ≤ i by omega) j)
  · intro i j hj
    exact congrArg Fin.val (rows_period group16.add
      (X_period c.p c.L c.U c.B) i j (by omega))
  · intro t a ha
    have eq (b : Nat) : occ (fun i j _ => grid c.left i j) b (c.r+c.p*t) =
        c.freq (c.r+c.p*t) b := by
      apply tri_congr_on
      intro i j k he
      change (if grid c.left i j = b then 1 else 0) =
        if grid (c.top (c.r+c.p*t)) i j = b then 1 else 0
      rw [c.left_eq hR (c.r+c.p*t) i j (by omega)]
    rw [eq, eq, c.along v t a ha]

end Record16
end Codes


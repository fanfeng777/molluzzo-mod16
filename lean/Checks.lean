import Packed
import Ends
import Second

/-!
The finite tests for words over Z/16Z. Packed arithmetic is proved
equivalent to the defining adjacent sums and ordinary counting.
-/
namespace Codes
open Packed Ends
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

abbrev Letter := Fin 16
abbrev Word := Nat → Letter

def group16 : Group Letter where
  add x y := ⟨(x.val + y.val)%16, by omega⟩
  neg x := ⟨(16-x.val)%16, by omega⟩
  zero := ⟨0,by decide⟩
  assoc := by intro a b c; apply Fin.ext; simp only; omega
  comm := by intro a b; apply Fin.ext; simp only; omega
  add_zero := by intro a; apply Fin.ext; simp only; omega
  add_neg := by intro a; apply Fin.ext; simp only; omega

/-- A hexadecimal integer, read most significant digit first with leading
zeros restored to the specified length. -/
def hexWord (n x j : Nat) : Letter :=
  ⟨(x >>> (4*(n-1-j))) % 16, Nat.mod_lt _ (by decide)⟩

def grid (F : Word) (i j : Nat) := (rows group16.add F i j).val

theorem grid_rec (F : Word) : Recurs (grid F) := by
  intro i j
  unfold grid
  rw [rows]
  rfl

def pack (F : Word) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, t => (F t).val + 65536 * pack F n (t+1)

theorem pack_read (F : Word) (n t j : Nat) (hj : j < n) :
    digit (pack F n t) j = (F (t+j)).val := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    have hf := (F t).isLt
    rw [pack]
    cases j with
    | zero => simp only [digit,Nat.add_zero]; omega
    | succ j =>
      rw [digit, show ((F t).val + 65536 * pack F n (t+1))/65536 =
        pack F n (t+1) by omega, ih (t+1) j (by omega), show t+1+j = t+j.succ by omega]

theorem reads_pack (F : Word) (n : Nat) : Reads n (pack F n 0) (grid F 0) := by
  intro j hj
  rw [pack_read F n 0 j hj, Nat.zero_add]
  rfl

def evolved (F : Word) (m t : Nat) := advance m t (pack F (m+t) 0)

theorem reads_evolved (F : Word) (m t : Nat) : Reads m (evolved F m t) (grid F t) :=
  reads_advance m t _ _ (grid_rec F) (reads_pack F _)

def verifyPeriod (p b h : Nat) (F : Word) : Bool :=
  clean (b+p) (evolved F (b+p) (h+p)) == clean (b+p) (evolved F (b+p) h)

theorem period_sound (p b h : Nat) (F : Word) (ok : verifyPeriod p b h F = true) :
    Test group16.add p b h F := by
  intro j hj
  apply Fin.ext
  exact reads_eq (b+p) _ _ _ _ (reads_evolved F _ (h+p)) (reads_evolved F _ h)
    (eq_of_beq ok) j hj

def tri (F : Word) (n a : Nat) := countTri a n (pack F n 0)

theorem tri_sound (F : Word) (n a : Nat) (ha : a < 16) (hn : n < 65535) :
    tri F n a = occ (fun i j _ => grid F i j) a n :=
  packed_occ n _ a _ ha hn (fun i j _ => (grid_rec F i j).trans (by rw [Nat.add_comm]))
    (fun j _ hj => reads_pack F n j (by omega))

/-- Read a rectangle with w columns and t rows, one row per step. -/
def rect (w a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => countRow w x a + rect w a t (nextRow (w+t) x)

theorem count_interval (x a w : Nat) (f : Nat → Nat) (s : Nat) (hw : w < 65535)
    (ha : a < 16) (hr : ∀ j, j<w → digit x j = f (s+j)) :
    countRow w x a = sumFrom s w (fun j => if f j = a then 1 else 0) := by
  induction w generalizing x s with
  | zero => simp [sumFrom,countRow]
  | succ w ih =>
    have h0 := hr 0 (by omega)
    rw [digit,Nat.add_zero] at h0
    rw [count_succ w x a ha hw, sumFrom, h0]
    apply congrArg (Nat.add _)
    apply ih _ _ (by omega)
    intro j hj
    rw [show s+1+j = s+(j+1) by omega]
    exact hr (j+1) (by omega)

theorem rect_sound (A : Nat → Nat → Nat) (w a t x h : Nat)
    (hw : w < 65535) (ha : a < 16) (hc : Recurs A) (hr : Reads (w+t) x (A h)) :
    rect w a t x = sumFrom h t (fun i =>
      sumFrom 0 w (fun j => if A i j = a then 1 else 0)) := by
  induction t generalizing h x with
  | zero => rfl
  | succ t ih =>
    rw [rect,sumFrom,count_interval x a w (A h) 0 hw ha
        (fun j hj => by rw [Nat.zero_add]; exact hr j (by omega))]
    apply congrArg (Nat.add _)
    apply ih
    intro j hj
    exact (reads_next (w+t) x (A h) hr j hj).trans (hc h j).symm

def square (F : Word) (h p a : Nat) := rect p a p (evolved F (p+p) h)

theorem square_sound (F : Word) (h p a : Nat) (hp : p < 65535) (ha : a < 16) :
    square F h p a = boxSum h 0 p (fun i j => if grid F i j = a then 1 else 0) :=
  rect_sound _ _ _ _ _ _ hp ha (grid_rec F) (reads_evolved F (p+p) h)

end Codes


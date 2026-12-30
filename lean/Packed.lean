import Definition
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Packed
def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 65536 * ones n

def clean (n x : Nat) := x &&& (15 * ones n)
def nextRow (n x : Nat) :=
  let y := clean (n+1) x
  y + y/65536
def diff (n x a : Nat) :=
  let z := (clean n x ^^^ (a * ones n)) + 15 * ones n
  z &&& (16 * ones n)
def countRow (n x a : Nat) := n - ((diff n x a / 16) % 65535)

def countTri (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => countRow (m+1) x a + countTri a m (nextRow m x)


/- Each lane has sixteen bits. Only the low four encode a residue.
   This leaves twelve guard bits, so adjacent sums produce no carry. -/
def digit (x : Nat) : Nat → Nat
  | 0 => x%16
  | j+1 => digit (x/65536) j

theorem digit_lt (x j : Nat) : digit x j < 16 := by
  induction j generalizing x with
  | zero => simp only [digit]; omega
  | succ j ih => exact ih _

theorem rep (n a : Nat) : a * ones (n+1) = a + 65536*(a*ones n) := by
  rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem splitAnd (x y : Nat) :
    x &&& y = (x%65536 &&& y%65536) + 65536*(x/65536 &&& y/65536) := by
  have h := Nat.mod_add_div (x &&& y) 65536
  change (x &&& y) % 2^16 + 65536*((x &&& y)/2^16) = _ at h
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at h
  exact h.symm

theorem splitXor (x y : Nat) :
    x ^^^ y = (x%65536 ^^^ y%65536) + 65536*(x/65536 ^^^ y/65536) := by
  have h := Nat.mod_add_div (x ^^^ y) 65536
  change (x ^^^ y) % 2^16 + 65536*((x ^^^ y)/2^16) = _ at h
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow] at h
  exact h.symm

theorem clean_succ (n x : Nat) :
    clean (n+1) x = x%16 + 65536 * clean n (x/65536) := by
  unfold clean
  rw [splitAnd, rep, show (15 + 65536*(15*ones n))%65536 = 15 by omega,
    show (15 + 65536*(15*ones n))/65536 = 15*ones n by omega]
  have hh : x%65536 &&& 15 = x%16 := by
    change x%65536 &&& (2^4-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hh]

theorem digit_clean (n x j : Nat) (hj : j < n) :
    digit (clean n x) j = digit x j := by
  induction j generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [digit, digit, clean_succ]; omega
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, digit, clean_succ, show (x%16+65536*clean n (x/65536))/65536 =
          clean n (x/65536) by omega]
      exact ih n _ (by omega)

theorem digit_add (n x y j : Nat) (hj : j < n) :
    digit (clean n x + clean n y) j = (digit x j + digit y j) % 16 := by
  induction j generalizing n x y with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, digit, digit, clean_succ, clean_succ]
      omega
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, digit, digit, clean_succ, clean_succ,
        show (x%16+65536*clean n (x/65536)+(y%16+65536*clean n (y/65536)))/65536 =
          clean n (x/65536) + clean n (y/65536) by omega]
      exact ih n _ _ (by omega)

theorem clean_again (n x : Nat) : clean n (clean (n+1) x) = clean n x := by
  induction n generalizing x with
  | zero => simp [clean, ones]
  | succ n ih =>
    rw [clean_succ (n+1), clean_succ n _, clean_succ n x,
      show (x%16+65536*clean (n+1) (x/65536))%16 = x%16 by omega,
      show (x%16+65536*clean (n+1) (x/65536))/65536 = clean (n+1) (x/65536) by omega,
      ih]

theorem clean_id (n x : Nat) : clean n (clean n x) = clean n x := by
  simp only [clean,Nat.and_assoc,Nat.and_self]

theorem digit_next (n x j : Nat) (hj : j < n) :
    digit (nextRow n x) j = (digit x j + digit x (j+1)) % 16 := by
  have he : clean (n+1) x/65536 = clean n (x/65536) := by rw [clean_succ]; omega
  unfold nextRow
  simp only [he]
  have hd : clean (n+1) (clean n (x/65536)) = clean n (x/65536) := by
    rw [show clean (n+1) (clean n (x/65536)) = clean n (clean (n+1) (x/65536)) by
      unfold clean; rw [Nat.and_assoc, Nat.and_comm (15*ones n), ← Nat.and_assoc], clean_again]
  have eq := digit_add (n+1) x (clean n (x/65536)) j (by omega)
  rw [hd, digit_clean n _ j hj] at eq
  exact eq


private theorem hit (x a : Nat) (hx : x < 16) (ha : a < 16) :
    (x ^^^ a) + 15 < 65536 ∧
    (((x ^^^ a) + 15) &&& 16) = (if x = a then 0 else 16) := by
  have h : ∀ x a : Fin 16, (x.val ^^^ a.val) + 15 < 65536 ∧
      (((x.val ^^^ a.val) + 15) &&& 16) = (if x.val = a.val then 0 else 16) := by
    decide +kernel
  exact h ⟨x,hx⟩ ⟨a,ha⟩

theorem diff_succ (n x a : Nat) (ha : a < 16) :
    diff (n+1) x a = (if x%16 = a then 0 else 16) + 65536 * diff n (x/65536) a := by
  have hh := hit (x%16) a (by omega) ha
  have hx : (clean (n+1) x ^^^ a*ones (n+1)) =
      (x%16 ^^^ a) + 65536*(clean n (x/65536) ^^^ (a*ones n)) := by
    rw [splitXor,clean_succ,rep,
      show (x%16+65536*clean n (x/65536))%65536=x%16 by omega,
      show (x%16+65536*clean n (x/65536))/65536=clean n (x/65536) by omega,
      show (a+65536*(a*ones n))%65536=a by omega,
      show (a+65536*(a*ones n))/65536=a*ones n by omega]
  unfold diff
  simp only [hx]
  rw [splitAnd, rep n 15, rep n 16]
  let t := clean n (x/65536) ^^^ (a * ones n)
  rw [show ((x%16 ^^^ a)+65536*t+(15+65536*(15*ones n)))%65536 = (x%16 ^^^ a)+15 by omega,
      show ((x%16 ^^^ a)+65536*t+(15+65536*(15*ones n)))/65536 = t+15*ones n by omega,
      show (16+65536*(16*ones n))%65536=16 by omega,
      show (16+65536*(16*ones n))/65536=16*ones n by omega, hh.2]

theorem diff_divisible (n x a : Nat) (ha : a < 16) : diff n x a % 16 = 0 := by
  cases n with
  | zero => simp [diff,ones]
  | succ n => rw [diff_succ n x a ha]; split <;> omega

theorem diff_bound (n x a : Nat) (ha : a < 16) (hn : n < 65535) :
    (diff n x a /16) % 65535 ≤ n := by
  induction n generalizing x with
  | zero => simp [diff,ones]
  | succ n ih =>
    have ind := ih (x/65536) (by omega)
    have hd := diff_divisible n (x/65536) a ha
    rw [diff_succ n x a ha]
    split <;> omega

theorem count_succ (n x a : Nat) (ha : a < 16) (hn : n+1 < 65535) :
    countRow (n+1) x a = (if x%16 = a then 1 else 0) + countRow n (x/65536) a := by
  unfold countRow
  have hb := diff_bound n (x/65536) a ha (by omega)
  have hd := diff_divisible n (x/65536) a ha
  rw [diff_succ n x a ha]
  split <;> omega


/-- The low n lanes encode f in order from left to right. -/
def Reads (n x : Nat) (f : Nat → Nat) : Prop := ∀ j, j<n → digit x j = f j

def Recurs (A : Nat → Nat → Nat) : Prop :=
  ∀ i j, A (i+1) j = (A i j + A i (j+1)) % 16

theorem reads_next (n x : Nat) (f : Nat → Nat) (h : Reads (n+1) x f) :
    Reads n (nextRow n x) (fun j => (f j + f (j+1))%16) := by
  intro j hj
  rw [digit_next n x j hj, h j (by omega), h (j+1) (by omega)]

theorem reads_count (n x a : Nat) (f : Nat → Nat → Nat) (ha : a < 16)
    (hn : n < 65535) (h : ∀ j k, j+k+1=n → digit x j = f j k) :
    countRow n x a = lineSum n (fun j k => if f j k = a then 1 else 0) := by
  induction n generalizing x f with
  | zero => simp [countRow,lineSum]
  | succ n ih =>
    rw [count_succ n x a ha hn, lineSum, ← h 0 n (by omega), digit]
    exact congrArg (fun z => (if x%16 = a then 1 else 0) + z)
      (ih (x/65536) (fun j k => f (j+1) k) (by omega)
        (fun j k hh => h (j+1) k (by omega)))

theorem packed_occ (n x a : Nat) (f : Nat → Nat → Nat → Nat)
    (ha : a < 16) (hn : n < 65535)
    (recF : ∀ i j k, f (i+1) j k = (f i (j+1) k + f i j (k+1)) % 16)
    (htop : ∀ j k, j+k+1=n → digit x j = f 0 j k) :
    countTri a n x = occ f a n := by
  unfold occ
  induction n generalizing x f with
  | zero => rfl
  | succ n ih =>
    rw [countTri, triSum, reads_count (n+1) x a (f 0) ha hn htop]
    apply congrArg (Nat.add _)
    apply ih _ (fun i j k => f (i+1) j k) (by omega) (fun i j k => recF (i+1) j k)
    intro j k hj
    rw [digit_next n x j (by omega), htop j (k+1) (by omega),
      htop (j+1) k (by omega), recF, Nat.add_comm]

/-- Evolve a finite row t times, leaving m lanes. -/
def advance (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => advance m t (nextRow (m+t) x)

theorem reads_advance (m t x : Nat) (A : Nat → Nat → Nat) (h : Recurs A)
    (ht : Reads (m+t) x (A 0)) : Reads m (advance m t x) (A t) := by
  induction t generalizing x A with
  | zero => exact ht
  | succ t ih =>
    have hy := reads_next (m+t) x (A 0) ht
    have hh : Reads (m+t) (nextRow (m+t) x) (A 1) := by
      intro j hj
      exact (hy j hj).trans (h 0 j).symm
    exact ih _ (fun i j => A (i+1) j) (fun i j => h (i+1) j) hh

theorem reads_eq (m x y : Nat) (f g : Nat → Nat)
    (hx : Reads m x f) (hy : Reads m y g) (he : clean m x = clean m y)
    (j : Nat) (hj : j < m) : f j = g j := by
  rw [← hx j hj, ← hy j hj, ← digit_clean m x j hj, he, digit_clean m y j hj]

end Packed


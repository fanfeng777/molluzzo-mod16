import EndCount

/-!
# Relation to the one-ended criterion

This file formalizes the last paragraph of Section 3. Removing the suffix
of length R leaves the triangle of the left extension. For each k below R
the remaining line splits into a segment of the right extension and a
corner of length L. One step adds a full period to the segment and
leaves the corner unchanged.
-/
namespace Ends

universe u
variable {G : Type u} {p L s R n h j i k : Nat} {U B V : Nat → G}

private theorem shift_start (a b m : Nat) (q : Nat → Nat) :
    sumFrom (a+b) m q = sumFrom b m (fun i => q (a+i)) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [sumFrom, sumFrom, Nat.add_assoc, ih]

private theorem append (a m t : Nat) (q : Nat → Nat) :
    sumFrom a (m+t) q = sumFrom a m q + sumFrom (a+m) t q := by
  induction m generalizing a with
  | zero => simp [sumFrom]
  | succ m ih =>
    rw [Nat.succ_add, sumFrom, sumFrom, ih, show a+1+m = a+(m+1) by omega]
    omega

private theorem sum_plus (a m : Nat) (q d : Nat → Nat) :
    sumFrom a m (fun i => q i + d i) = sumFrom a m q + sumFrom a m d := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [sumFrom, sumFrom, sumFrom, ih]
    omega

private theorem periodic_window (q : Nat → Nat) (hq : PeriodFrom p h q)
    (ha : h ≤ i) : sumFrom i p q = sumFrom h p q := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ha
  subst i
  clear ha
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := append (h+m) p 1 q
    simp only [sumFrom, hq (h+m) (by omega)] at e
    change sumFrom (h+m+1) p q = _
    omega

/-- The line with k fixed, summed from top to bottom. -/
def lineAt (n k : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  sumFrom 0 (n-k) (fun i => f i (n-k-1-i) k)

private theorem drop_last (m : Nat) (f : Nat → Nat → Nat) :
    lineSum (m+1) f = lineSum m (fun j k => f j (k+1)) + f m 0 := by
  induction m generalizing f with
  | zero => simp [lineSum]
  | succ m ih =>
    rw [lineSum, ih (fun j => f (j+1)), lineSum]
    omega

private theorem drop_edge (m : Nat) (f : Nat → Nat → Nat → Nat) :
    triSum (m+1) f = triSum m (fun i j k => f i j (k+1)) + lineAt (m+1) 0 f := by
  induction m generalizing f with
  | zero => simp [triSum, lineSum, lineAt, sumFrom]
  | succ m ih =>
    rw [triSum, drop_last, ih (fun i => f (i+1)),
      triSum]
    simp only [lineAt, Nat.sub_zero, Nat.add_sub_cancel]
    rw [sumFrom.eq_2 0 _ (m+1), shift_start 1 0 (m+1)]
    simp only [Nat.sub_zero, Nat.add_comm 1, Nat.add_sub_add_right]
    omega

private theorem split_tri (n R : Nat) (f : Nat → Nat → Nat → Nat) (hr : R ≤ n) :
    triSum n f = triSum (n-R) (fun i j k => f i j (k+R)) +
      sumFrom 0 R (fun k => lineAt n k f) := by
  induction R generalizing n f with
  | zero => simp [sumFrom]
  | succ R ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [drop_edge, ih n (fun i j k => f i j (k+1)) (by omega), sumFrom,
        shift_start 1 0 R]
      simp only [lineAt, Nat.succ_sub_succ_eq_sub, Nat.add_comm 1, Nat.add_assoc]
      omega

private theorem prefix_rows (A : Group G) (p L n : Nat) (U B V : Nat → G)
    (e : i+j < n) :
    rows A.add (X p L U B) i j = rows A.add (word p L 0 n U B V) i j := by
  induction i generalizing j with
  | zero =>
    rw [rows, rows]
    simp only [X, word, Nat.sub_zero, if_pos (show j < n by omega)]
  | succ i ih =>
    rw [rows, rows, ih (j := j) (by omega), ih (j := j+1) (by omega)]

/-- Exactly the R lines discarded when only the left extension is kept. -/
def suffixSum (A : Group G) (p L s R n : Nat) (U B V : Nat → G) (w : G → Nat) : Nat :=
  sumFrom 0 R (fun k => lineAt n k (fun i j k => w (H A p L s R U B V i j k)))

theorem prefix_split (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (hn : L + R ≤ n) (hc : n % p = (L+s+R) % p) (w : G → Nat) :
    C A p L R n U B V w =
      C A p L 0 (n-R) U B V w + suffixSum A p L s R n U B V w := by
  rw [← count_on_plane A hp U B V hn hc w, split_tri n R _ (by omega)]
  apply congrArg (fun x => x + suffixSum A p L s R n U B V w)
  apply tri_congr_on
  intro i j k e
  have hh : (i+j+(k+R)+1) % p = (L+s+R) % p := by
    rw [show i+j+(k+R)+1 = n by omega, hc]
  exact congrArg w ((H_left A hp U B V (by omega) hh).trans
    (prefix_rows A p L (n-R) U B V (by omega)))

/-- The last L positions in the line at k, written from top to bottom. -/
def corner (A : Group G) (p L s R n k : Nat) (U B V : Nat → G) (w : G → Nat) : Nat :=
  sumFrom 0 L (fun j => w (H A p L s R U B V (n-k-L+j) (L-1-j) k))

theorem suffix_line (A : Group G) (hp : 0 < p) (U B V : Nat → G)
    (s : Nat) (hn : L + R ≤ n) (hk : k < R) (w : G → Nat) :
    lineAt n k (fun i j k => w (H A p L s R U B V i j k)) =
    sumFrom 0 (n-k-L) (fun i => w (rows A.add (Y p s R B V) i k)) +
      corner A p L s R n k U B V w := by
  let q := fun i => w (H A p L s R U B V i (n-k-1-i) k)
  have e := append 0 (n-k-L) L q
  have es := shift_start (n-k-L) 0 L q
  rw [Nat.add_zero] at es
  rw [Nat.sub_add_cancel (by omega : L ≤ n-k), Nat.zero_add, es] at e
  refine e.trans ?_
  congr 1
  · apply sumFrom_congr
    intro i _ hi
    exact congrArg w (H_right A hp U B V s R i k (by omega))
  · apply sumFrom_congr
    intro j _ hj
    dsimp only [q]
    rw [show n-k-1-(n-k-L+j) = L-1-j by omega]

theorem corner_fixed (A : Group G) (hp : 0 < p) (ht : Tests A p L s R h U B V)
    (hs : h + L + R ≤ n+1) (hk : k < R) (w : G → Nat) :
    corner A p L s R (n+p) k U B V w = corner A p L s R n k U B V w := by
  apply sumFrom_congr
  intro j _ hj
  rw [show n+p-k-L+j = n-k-L+j+p by omega]
  exact congrArg w (H_period_i A hp ht _ _ _ (by omega))

/-- Each of the R lines gains one period, independent of n. -/
theorem suffix_step (A : Group G) (hp : 0 < p) (ht : Tests A p L s R h U B V)
    (hn : L + R ≤ n) (hs : h + L + R ≤ n+1) (w : G → Nat) :
    suffixSum A p L s R (n+p) U B V w =
      suffixSum A p L s R n U B V w +
      sumFrom 0 R (fun k => sumFrom h p (fun i => w (rows A.add (Y p s R B V) i k))) := by
  unfold suffixSum
  rw [← sum_plus]
  apply sumFrom_congr
  intro k _ hk
  have hr : k < R := by omega
  have hq : PeriodFrom p h (fun i => w (rows A.add (Y p s R B V) i k)) :=
    fun i hi => congrArg w (test_vertical A.add hp (Y_period p s R B V) ht.ty hi k)
  rw [suffix_line A hp U B V s (by omega) hr, suffix_line A hp U B V s hn hr,
    corner_fixed A hp ht hs hr, show n+p-k-L = n-k-L+p by omega,
    append, Nat.zero_add, periodic_window _ hq (by omega : h ≤ n-k-L)]
  omega

/-- The suffix contributes zero to the second difference. -/
theorem suffix_second (A : Group G) (hp : 0 < p) (ht : Tests A p L s R h U B V)
    (hn : L + R ≤ n) (hs : h + L + R ≤ n+1) (w : G → Nat) :
    suffixSum A p L s R (n+p+p) U B V w + suffixSum A p L s R n U B V w =
    2 * suffixSum A p L s R (n+p) U B V w := by
  have h₀ := suffix_step A hp ht hn hs w
  have h₁ := suffix_step A hp ht (n := n+p) (by omega) (by omega) w
  omega

/-- When the suffix is empty, the reflected test follows from the core test. -/
theorem reflected_test (A : Group G) (hp : 0 < p) (s : Nat) (V : Nat → G)
    (tz : Test A.add p 0 h (Z p B)) :
    Test A.add p 0 h (Y p s 0 B V) := by
  intro k _
  let x := shift p s (h+k+1)
  have h₀ : (h + x + k + 1) % p = (0 + s + 0) % p := by
    rw [show h+x+k+1 = x+(h+k+1) by omega, Nat.zero_add, Nat.add_zero]
    exact shift_phase hp s (h+k+1)
  have h₁ : (h + p + x + k + 1) % p = (0 + s + 0) % p := by
    rw [show h+p+x+k+1 = h+x+k+1+p by omega, Nat.add_mod_right, h₀]
  rw [rows_Y_center A hp B V (Nat.zero_le k) h₁,
    rows_Y_center A hp B V (Nat.zero_le k) h₀]
  exact test_vertical A.add hp (Z_period p B) tz (Nat.le_refl h) _

/-- The two tests of the one-ended version are sufficient. -/
theorem prefix_second (A : Group G) (hp : 0 < p)
    (tx : Test A.add p L h (X p L U B)) (tz : Test A.add p 0 h (Z p B))
    (V : Nat → G) (hn : L ≤ n) (hs : h+L ≤ n+1) (w : G → Nat) :
    C A p L 0 (n+p+p) U B V w + C A p L 0 n U B V w =
    2 * C A p L 0 (n+p) U B V w + Q A p h B w := by
  have tests : Tests A p L (n-L) 0 h U B V := ⟨tx, reflected_test A hp _ V tz, tz⟩
  exact count_second A hp tests hn hs (by rw [show L+(n-L)+0=n by omega]) w

end Ends


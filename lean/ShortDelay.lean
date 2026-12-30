import PeriodLower

/-!
The short-delay obstruction for modulus 16. This proves the specialization
of Lin's Proposition S6 (https://hexagonmath.org/pdf/2612.01894v1, pp. 83–84)
by summing blocks of 32 terms. The argument uses no external theorem.
-/

namespace ShortDelay16

/-- A sum of n terms beginning at s. -/
private def seg (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f s + seg f (s+1) n

private theorem seg_append (f : Nat → Nat) (s m n : Nat) :
    seg f s (m+n) = seg f s m + seg f (s+m) n := by
  induction m generalizing s with
  | zero => simp [seg]
  | succ m ih =>
    rw [Nat.succ_add, seg, seg, ih, Nat.add_assoc (f s),
      show s+1+m = s+(m+1) by omega]

private theorem seg_next (f : Nat → Nat) (s n : Nat) :
    seg f s (n+1) = seg f s n + f (s+n) := by
  rw [seg_append]
  simp only [seg, Nat.add_zero]

private theorem seg_period (f : Nat → Nat) (p s : Nat) (hp : f (s+p) = f s) :
    seg f (s+1) p = seg f s p := by
  have h := seg_next f s p
  rw [seg] at h
  omega

private theorem add16 {a b c d : Nat} (h : a % 16 = b % 16)
    (k : c % 16 = d % 16) : (a+c) % 16 = (b+d) % 16 := by omega

private theorem mul16 (k : Nat) {a b : Nat} (h : a % 16 = b % 16) :
    (k*a) % 16 = (k*b) % 16 := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/- A block encodes the endpoint and the sum of a triangular linear recurrence.
Doubling the block is just composition of these four identities. -/
private structure Block (u v w : Nat → Nat) (r b c d e f : Nat) : Prop where
  hu : ∀ i, u (i+r) % 16 = (u i + b*v i + c*w i) % 16
  hv : ∀ i, v (i+r) % 16 = (v i + b*w i) % 16
  hw : ∀ i, w (i+r) % 16 = w i % 16
  hs : ∀ i, seg u i r % 16 = (d*u i + e*v i + f*w i) % 16

private theorem Block.twice {u v w : Nat → Nat} {r b c d e f : Nat}
    (h : Block u v w r b c d e f) :
    Block u v w (r+r) (b+b) (c+b*b+c) (d+d) (e+d*b+e) (f+d*c+e*b+f) := by
  constructor
  · intro i
    rw [← Nat.add_assoc, h.hu]
    refine (add16 (add16 (h.hu i) (mul16 b (h.hv i))) (mul16 c (h.hw i))).trans ?_
    congr 1
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  · intro i
    rw [← Nat.add_assoc, h.hv]
    refine (add16 (h.hv i) (mul16 b (h.hw i))).trans ?_
    congr 1
    simp only [Nat.add_mul]
    ac_rfl
  · intro i
    rw [← Nat.add_assoc, h.hw, h.hw]
  · intro i
    rw [seg_append]
    have h2 := (h.hs (i+r)).trans
      (add16 (add16 (mul16 d (h.hu i)) (mul16 e (h.hv i))) (mul16 f (h.hw i)))
    refine (add16 (h.hs i) h2).trans ?_
    congr 1
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl

private theorem seg_zero32 (u : Nat → Nat) (h : ∀ i, seg u i 32 % 16 = 0)
    (p : Nat) (hp : 32 ∣ p) (s : Nat) : seg u s p % 16 = 0 := by
  obtain ⟨m, rfl⟩ := hp
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, seg_append]
    have he := h (s+32*m)
    omega

/-- In the vertical direction the differences form a quadratic sequence. -/
private theorem sum_plus (u v w : Nat → Nat)
    (hu : ∀ i, u (i+1) % 16 = (u i + v i) % 16)
    (hv : ∀ i, v (i+1) % 16 = (v i + w i) % 16)
    (hw : ∀ i, w (i+1) % 16 = w i % 16)
    (p : Nat) (hp : 32 ∣ p) (s : Nat) : seg u s p % 16 = 0 := by
  have h : Block u v w 1 1 0 1 0 0 := by
    constructor
    · simpa using hu
    · simpa using hv
    · exact hw
    · intro i
      simp [seg]
  apply seg_zero32 _ _ _ hp
  intro i
  have hi : seg u i 32 % 16 = (32*u i + 496*v i + 4960*w i) % 16 :=
    h.twice.twice.twice.twice.twice.hs i
  omega

/-- In the horizontal direction the differences alternate in sign.
Taking two steps restores the positive diagonal in the recurrence. -/
private theorem sum_minus (u v w : Nat → Nat)
    (hu : ∀ i, (u i + u (i+1)) % 16 = v i % 16)
    (hv : ∀ i, (v i + v (i+1)) % 16 = w i % 16)
    (hw : ∀ i, (w i + w (i+1)) % 16 = 0)
    (p : Nat) (hp : 32 ∣ p) (s : Nat) : seg u s p % 16 = 0 := by
  have h : Block u v w 2 14 1 0 1 0 := by
    constructor
    · intro i
      have h0 := hu i
      have h1 := hu (i+1)
      have h2 := hv i
      rw [show i+2 = i+1+1 by rfl]
      omega
    · intro i
      have h0 := hv i
      have h1 := hv (i+1)
      have h2 := hw i
      rw [show i+2 = i+1+1 by rfl]
      omega
    · intro i
      have h0 := hw i
      have h1 := hw (i+1)
      rw [show i+2 = i+1+1 by rfl]
      omega
    · intro i
      simpa [seg] using hu i
  apply seg_zero32 _ _ _ hp
  intro i
  have hi : seg u i 32 % 16 = (0*u i + 16*v i + 1680*w i) % 16 :=
    h.twice.twice.twice.twice.hs i
  omega

/- Boundary sums and the recurrence modulo 16. Multiplication by 15
represents negation, so the unbounded differences remain natural numbers. -/

private def Rec (A : Nat → Nat → Nat) : Prop :=
  ∀ i j, A (i+1) j % 16 = (A i j + A i (j+1)) % 16

private theorem Rec.diff {A B : Nat → Nat → Nat} (hA : Rec A) (hB : Rec B) :
    Rec (fun i j => A i j + 15*B i j) := by
  intro i j
  have ha := hA i j
  have hb := hB i j
  dsimp
  omega

private theorem seg_diff (p s : Nat) (f g : Nat → Nat) :
    seg (fun i => f i + 15*g i) s p = seg f s p + 15*seg g s p := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    rw [seg, seg, seg, ih]
    omega

private theorem Rec.row {A : Nat → Nat → Nat} (hA : Rec A) (i s p : Nat) :
    seg (A (i+1)) s p % 16 = (seg (A i) s p + seg (A i) (s+1) p) % 16 := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    have h := hA i s
    have hh := ih (s+1)
    simp only [seg]
    omega

private theorem Rec.column {A : Nat → Nat → Nat} (hA : Rec A) (j s p : Nat) :
    A (s+p) j % 16 = (A s j + seg (fun i => A i (j+1)) s p) % 16 := by
  induction p with
  | zero => simp [seg]
  | succ p ih =>
    have h := hA (s+p) j
    rw [← Nat.add_assoc, seg_next]
    omega

private theorem line_seg (n s : Nat) (f : Nat → Nat) :
    lineSum n (fun j _ => f (s+j)) = seg f s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have he : (fun j (_ : Nat) => f (s+(j+1))) = (fun j _ => f (s+1+j)) := by
      funext j k
      rw [show s+(j+1) = s+1+j by omega]
    rw [lineSum, seg, Nat.add_zero, he, ih]

/-- Summing the diagonal telescoping identity leaves two boundary strips. -/
private theorem Rec.boundary {A : Nat → Nat → Nat} (hA : Rec A) (n : Nat) :
    (triSum n (fun i j _ => A i j) + seg (A 0) 1 n) % 16 =
      seg (fun i => A i 0) 1 n % 16 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have hsub : Rec (fun i j => A (i+1) j) := fun i j => hA (i+1) j
    have hh := ih hsub
    have hr := hA.row 0 0 (n+1)
    rw [seg] at hr
    simp only [Nat.zero_add] at hr
    have hl := line_seg (n+1) 0 (A 0)
    simp only [Nat.zero_add] at hl
    rw [triSum, hl]
    conv => rhs; rw [seg]
    change (triSum n (fun i j _ => A (i+1) j) + seg (A 1) 1 n) % 16 =
      seg (fun i => A (i+1) 0) 1 n % 16 at hh
    have hshift (q s : Nat) :
        seg (fun i => A (i+1) 0) s q = seg (fun i => A i 0) (s+1) q := by
      induction q generalizing s with
      | zero => rfl
      | succ q hq => rw [seg, seg, hq]
    rw [hshift] at hh
    omega

/-- Over a horizontal period, each row sum doubles modulo 16.
Thus all such sums from row four onwards vanish. A signed block argument
compares the initial row to row p. -/
private theorem top_sum {A : Nat → Nat → Nat} (hA : Rec A)
    (p d s : Nat) (hd : d ≤ 3) (hs : d ≤ s) (hp : 4 ≤ p) (hp32 : 32 ∣ p)
    (hi : ∀ i j, d ≤ i → A (i+p) j = A i j)
    (hj : ∀ i j, d ≤ j → A i (j+p) = A i j) :
    seg (A 0) s p % 16 = 0 := by
  have twice (i : Nat) : seg (A (i+1)) s p % 16 = (2*seg (A i) s p) % 16 := by
    rw [hA.row, seg_period (A i) p s (hj i s hs), Nat.two_mul]
  have vanish (i : Nat) : seg (A (i+1+1+1+1)) s p % 16 = 0 := by
    have h1 := twice i
    have h2 := twice (i+1)
    have h3 := twice (i+1+1)
    have h4 := twice (i+1+1+1)
    omega
  have hp0 := vanish (p-4)
  rw [show p-4+1+1+1+1 = p by omega] at hp0
  let D := fun i j => A i j + 15*A (i+p) j
  have hB : Rec (fun i j => A (i+p) j) := by
    intro i j
    dsimp
    rw [show i+1+p = i+p+1 by omega]
    exact hA (i+p) j
  have hD : Rec D := hA.diff hB
  have hz (j : Nat) : D 3 j % 16 = 0 := by
    dsimp [D]
    rw [hi 3 j hd]
    omega
  have h := sum_minus (D 0) (D 1) (D 2)
    (fun j => (hD 0 j).symm) (fun j => (hD 1 j).symm)
    (fun j => (hD 2 j).symm.trans (hz j)) p hp32 s
  dsimp [D] at h
  rw [Nat.zero_add, seg_diff] at h
  omega

/-- Summing vertically over one period kills every positive column.
A quadratic block argument compares column zero to column p. -/
private theorem left_sum {A : Nat → Nat → Nat} (hA : Rec A)
    (p d s : Nat) (hd : d ≤ 3) (hs : d ≤ s) (hp : 0 < p) (hp32 : 32 ∣ p)
    (hi : ∀ i j, d ≤ i → A (i+p) j = A i j)
    (hj : ∀ i j, d ≤ j → A i (j+p) = A i j) :
    seg (fun i => A i 0) s p % 16 = 0 := by
  have hp0 : seg (fun i => A i p) s p % 16 = 0 := by
    have hh := hA.column (p-1) s p
    rw [hi s (p-1) hs, show p-1+1 = p by omega] at hh
    omega
  let E := fun i j => A i j + 15*A i (j+p)
  have hB : Rec (fun i j => A i (j+p)) := by
    intro i j
    dsimp
    rw [show j+1+p = j+p+1 by omega]
    exact hA i (j+p)
  have hE : Rec E := hA.diff hB
  have hz (i : Nat) : E i 3 % 16 = 0 := by
    dsimp [E]
    rw [hj i 3 hd]
    omega
  have hw (i : Nat) : E (i+1) 2 % 16 = E i 2 % 16 := by
    have hh : E (i+1) 2 % 16 = (E i 2 + E i 3) % 16 := hE i 2
    have he := hz i
    omega
  have h := sum_plus (fun i => E i 0) (fun i => E i 1) (fun i => E i 2)
    (fun i => hE i 0) (fun i => hE i 1) hw p hp32 s
  dsimp [E] at h
  rw [Nat.zero_add, seg_diff] at h
  omega

/-- The sum of the entries is unchanged modulo 16 after one period. -/
private theorem same_total {A : Nat → Nat → Nat} (hA : Rec A)
    (p d n : Nat) (hd : d ≤ 3) (hn : d ≤ n+1) (hp : 4 ≤ p) (hp32 : 32 ∣ p)
    (hi : ∀ i j, d ≤ i → A (i+p) j = A i j)
    (hj : ∀ i j, d ≤ j → A i (j+p) = A i j) :
    triSum (n+p) (fun i j _ => A i j) % 16 = triSum n (fun i j _ => A i j) % 16 := by
  have h0 := hA.boundary n
  have h1 := hA.boundary (n+p)
  rw [seg_append, seg_append, Nat.add_comm 1 n] at h1
  have ht := top_sum hA p d (n+1) hd hn hp hp32 hi hj
  have hl := left_sum hA p d (n+1) hd hn (by omega) hp32 hi hj
  omega

/- The integer sum of a balanced triangle is (0 + 1 + ... + 15) times
the common frequency. -/

private theorem tri_scale (n m : Nat) (f : Nat → Nat → Nat → Nat) :
    triSum n (fun i j k => m * f i j k) = m * triSum n f := by
  induction m with
  | zero =>
    have hz := tri_add n (fun _ _ _ => 0) (fun _ _ _ => 0)
    simp only [Nat.zero_mul, Nat.zero_add] at hz ⊢
    omega
  | succ m ih =>
    simp only [Nat.succ_mul, tri_add, ih]

private def weight (m x : Nat) := if x < m then x else 0

private theorem weight_succ (m x : Nat) :
    weight (m+1) x = weight m x + m * (if x = m then 1 else 0) := by
  unfold weight
  split <;> split <;> split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

private def series : Nat → Nat
  | 0 => 0
  | m+1 => series m + m

private theorem sum_weight (f : Nat → Nat → Nat → Nat) (n : Nat)
    (he : ∀ a, a < 16 → occ f a n = occ f 0 n) (m : Nat) (hm : m ≤ 16) :
    triSum n (fun i j k => weight m (f i j k)) = series m * occ f 0 n := by
  induction m with
  | zero =>
    have hz := tri_add n (fun _ _ _ => 0) (fun _ _ _ => 0)
    simp only [weight, Nat.not_lt_zero, if_false, series, Nat.zero_mul, Nat.zero_add] at hz ⊢
    omega
  | succ m ih =>
    simp only [weight_succ]
    rw [tri_add, tri_scale, ih (by omega), series, Nat.add_mul]
    change series m * occ f 0 n + m * occ f m n = _
    rw [he m (by omega)]

private theorem total_balanced (f : Nat → Nat → Nat → Nat) (n : Nat)
    (bd : ∀ i j k, f i j k < 16)
    (he : ∀ a, a < 16 → occ f a n = occ f 0 n) :
    triSum n f = 120 * occ f 0 n := by
  have hw (i j k : Nat) : weight 16 (f i j k) = f i j k := if_pos (bd i j k)
  have h := sum_weight f n he 16 (by decide)
  simp only [hw] at h
  exact h

private theorem divisibility (n p c e : Nat)
    (h32 : 32 ∣ p)
    (hc : 32*c = n*(n+1)) (he : 32*e = (n+p)*(n+p+1))
    (hs : (120*e) % 16 = (120*c) % 16) : 64 ∣ p := by
  obtain ⟨k, hk⟩ := h32
  have poly : (n+p)*(n+p+1) = n*(n+1) + p + 64*(n*k+16*k*k) := by
    have h1 : n*p = 32*(n*k) := by rw [hk, Nat.mul_left_comm n 32 k]
    have h2 : p*n = 32*(n*k) := by rw [Nat.mul_comm, h1]
    have h3 : p*p = 1024*(k*k) := by
      rw [hk, Nat.mul_mul_mul_comm]
    rw [Nat.mul_add (n+p) (n+p) 1, Nat.mul_one, Nat.add_mul n p (n+p),
      Nat.mul_add n n p, Nat.mul_add p n p, h1, h2, h3,
      Nat.mul_add n n 1, Nat.mul_one, Nat.mul_assoc 16 k k]
    omega
  omega

/-- For short delays the common period is a multiple of 64. -/
theorem short_dvd (p d : Nat) (hd : d ≤ 3) (hc : Common16 p d) : 64 ∣ p := by
  have hp32 := common16_dvd p d hc
  have hp96 := common16_lower p d hc
  obtain ⟨_, A, bd, recA, hi, hj, b, eqA⟩ := hc
  have hA : Rec A := by
    intro i j
    rw [recA, Nat.mod_mod]
  let F := fun i j (_ : Nat) => A i j
  let n := b+p
  have h0 : ∀ a, a < 16 → occ F a n = occ F 0 n := by
    simpa only [Nat.mul_one] using eqA 1
  have h1 : ∀ a, a < 16 → occ F a (n+p) = occ F 0 (n+p) := by
    simpa only [Nat.mul_two, ← Nat.add_assoc] using eqA 2
  have bdF : ∀ i j k, F i j k < 16 := fun i j _ => bd i j
  have freq (r : Nat) (he : ∀ a, a < 16 → occ F a r = occ F 0 r) :
      32 * occ F 0 r = r*(r+1) :=
    balanced_frequency r F (fun i j k _ => bdF i j k)
      (fun a b ha hb => (he a ha).trans (he b hb).symm) 0 (by decide)
  have hs : triSum (n+p) F % 16 = triSum n F % 16 :=
    same_total hA p d n hd (by omega) (by omega) hp32 hi hj
  rw [total_balanced F (n+p) bdF h1, total_balanced F n bdF h0] at hs
  exact divisibility n p _ _ hp32 (freq n h0) (freq (n+p) h1) hs

/- The remaining candidate below 192 is the power of two 128. -/

private theorem parity_power (A : Nat → Nat → Nat)
    (recA : ∀ i j, A (i+1) j = (A i j + A i (j+1)) % 16) (k : Nat) :
    ∀ i j, A (i+2^k) j % 2 = (A i j + A i (j+2^k)) % 2 := by
  induction k with
  | zero =>
    intro i j
    rw [Nat.pow_zero, recA]
    exact Nat.mod_mod_of_dvd _ (by decide)
  | succ k ih =>
    intro i j
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc i, ← Nat.add_assoc j]
    have h1 := ih (i+2^k) j
    have h2 := ih i j
    have h3 := ih i (j+2^k)
    omega

private theorem no128 (d : Nat) (hd : d ≤ 3) (hc : Common16 128 d) : False := by
  obtain ⟨_, A, bd, recA, hi, hj, b, eqA⟩ := hc
  have he (i j : Nat) (hi' : d ≤ i) (hj' : d ≤ j) : A i j % 2 = 0 := by
    have h : A (i+128) j % 2 = (A i j + A i (j+128)) % 2 := parity_power A recA 7 i j
    rw [hi i j hi', hj i j hj'] at h
    omega
  have upper := oddCells16_le A (b+128) d he
  have hcount := oddCells16_balanced A (b+128) bd (by simpa only [Nat.mul_one] using eqA 1)
  have lower : 4*(2*d*(b+128)) < (b+128)*(b+128+1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (b+128) (b+128+1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

end ShortDelay16

/-- Both delays at most three force a common period of at least 192. -/
theorem short_lower (p d : Nat) (hd : d ≤ 3) (hc : Common16 p d) : 192 ≤ p := by
  have h64 := ShortDelay16.short_dvd p d hd hc
  have h96 := common16_lower p d hc
  by_cases h : p = 128
  · subst p
    exact False.elim (ShortDelay16.no128 d hd hc)
  · omega

import Counting

/-!
Second differences of a triangular sum. The proof uses subtraction only
in coordinate indices, and never subtracts counts in the natural numbers.
-/

/-- The sum of `q` on the half-open interval [a,a+m). -/
def sumFrom : Nat → Nat → (Nat → Nat) → Nat
  | _, 0, _ => 0
  | a, m+1, q => q a + sumFrom (a+1) m q

/-- The sum on [h,h+p) × [l,l+p), with the row index first. -/
def boxSum (h l p : Nat) (g : Nat → Nat → Nat) : Nat :=
  sumFrom h p (fun i => sumFrom l p (g i))

theorem sumFrom_congr (a m : Nat) (q s : Nat → Nat)
    (e : ∀ i, a ≤ i → i < a+m → q i = s i) :
    sumFrom a m q = sumFrom a m s := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [sumFrom, sumFrom, e a (by omega) (by omega)]
    exact congrArg (fun z => s a + z)
      (ih (a+1) (fun i hl hu => e i (by omega) (by omega)))

theorem boxSum_congr (h l p : Nat) (q s : Nat → Nat → Nat)
    (e : ∀ i j, h ≤ i → i < h+p → l ≤ j → j < l+p → q i j = s i j) :
    boxSum h l p q = boxSum h l p s := by
  apply sumFrom_congr
  intro i hi hi'
  apply sumFrom_congr
  intro j hj hj'
  exact e i j hi hi' hj hj'

namespace Second

private theorem slide (a m : Nat) (q : Nat → Nat) :
    sumFrom (a+1) m q = sumFrom a m (fun i => q (i+1)) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [sumFrom, sumFrom, ih]

private theorem appendSum (a m n : Nat) (q : Nat → Nat) :
    sumFrom a (m+n) q = sumFrom a m q + sumFrom (a+m) n q := by
  induction m generalizing a with
  | zero => simp [sumFrom]
  | succ m ih =>
    rw [Nat.succ_add, sumFrom, sumFrom, ih, show a+1+m = a+(m+1) by omega]
    ac_rfl

private theorem addSum (a m : Nat) (q s : Nat → Nat) :
    sumFrom a m (fun i => q i + s i) = sumFrom a m q + sumFrom a m s := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [sumFrom, ih]
    ac_rfl

private theorem zeroSum (a m : Nat) : sumFrom a m (fun _ => 0) = 0 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [sumFrom, ih, Nat.zero_add]

private def rect (a b : Nat) (g : Nat → Nat → Nat) : Nat :=
  sumFrom 0 a (fun i => sumFrom 0 b (g i))

private theorem rect_cross (h l p : Nat) (g : Nat → Nat → Nat) :
    rect (h+p) (l+p) g + rect h l g =
      rect h (l+p) g + rect (h+p) l g + boxSum h l p g := by
  simp only [rect, boxSum, appendSum 0 h p, appendSum 0 l p, Nat.zero_add, addSum]
  ac_rfl

/-- Set a rectangular part of the triangle to zero. -/
private def outside (a b : Nat) (f : Nat → Nat → Nat → Nat) (i j k : Nat) : Nat :=
  if i < a ∧ j < b then 0 else f i j k

private theorem split_line (m b : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat)
    (hb : b ≤ m) (e : ∀ j k, j < b → j+k+1=m → f j k = g j) :
    lineSum m f = lineSum m (fun j k => if j < b then 0 else f j k) + sumFrom 0 b g := by
  induction b generalizing m f g with
  | zero => simp [sumFrom]
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h := ih m (fun j => f (j+1)) (fun j => g (j+1)) (by omega)
        (fun j k hj hjk => e (j+1) k (by omega) (by omega))
      rw [lineSum, lineSum, sumFrom, slide]
      simp only [Nat.zero_lt_succ, if_true, Nat.zero_add, Nat.succ_lt_succ_iff]
      rw [h, e 0 m (by omega) (by omega)]
      ac_rfl

/--
The condition `a+b ≤ m+1` includes the limiting case when the far corner
of the rectangle is exactly on the last diagonal of the triangle.
-/
private theorem split_tri (m a b : Nat) (f : Nat → Nat → Nat → Nat) (g : Nat → Nat → Nat)
    (hb : a+b ≤ m+1)
    (e : ∀ i j k, i < a → j < b → i+j+k+1=m → f i j k = g i j) :
    triSum m f = triSum m (outside a b f) + rect a b g := by
  induction a generalizing m f g with
  | zero =>
    have he : outside 0 b f = f := by
      funext i j k
      simp [outside]
    rw [he]
    simp [rect, sumFrom]
  | succ a ih =>
    cases m with
    | zero =>
      have : b = 0 := by omega
      subst b
      simp only [triSum, rect, sumFrom, zeroSum]
    | succ m =>
      have h := ih m (fun i => f (i+1)) (fun i => g (i+1)) (by omega)
        (fun i j k hi hj hijk => e (i+1) j k (by omega) hj (by omega))
      have t := split_line (m+1) b (f 0) (g 0) (by omega)
        (fun j k hj hjk => e 0 j k (by omega) hj (by omega))
      have hz : outside (a+1) b f 0 = (fun j k => if j < b then 0 else f 0 j k) := by
        funext j k
        simp [outside]
      have hs : (fun i j k => outside (a+1) b f (i+1) j k) =
          outside a b (fun i => f (i+1)) := by
        funext i j k
        simp [outside]
      rw [triSum, triSum, hz, hs, h, t]
      simp only [rect, sumFrom, slide 0 a]
      ac_rfl

/-- Zero extension commutes with cutting out the correspondingly enlarged rectangle. -/
private theorem slide_outside (a b h l : Nat) (f : Nat → Nat → Nat → Nat) :
    padTri a b 0 (outside h l f) = outside (h+a) (l+b) (padTri a b 0 f) := by
  funext i j k
  by_cases hi : a ≤ i
  · by_cases hj : b ≤ j
    · have ei : (i-a < h) ↔ i < h+a := by omega
      have ej : (j-b < l) ↔ j < l+b := by omega
      simp [padTri, padLine, outside, hi, hj, ei, ej]
    · simp [padTri, padLine, outside, hi, hj]
  · simp [padTri, outside, hi]

/--
Compare four triangles on the largest plane using zero extension.
Outside [0,h+p) × [0,l+p) the terms cancel in pairs by periodicity
in the first or the second coordinate, irrespective of the third.
-/
private theorem cancel_outside (f : Nat → Nat → Nat → Nat) (p h l n : Nat)
    (hi : ∀ i j k, h ≤ i → f (i+p) j k = f i j k)
    (hj : ∀ i j k, l ≤ j → f i (j+p) k = f i j k) :
    triSum (n+p+p) (outside (h+p) (l+p) f) + triSum n (outside h l f) =
      triSum (n+p) (outside h (l+p) f) + triSum (n+p) (outside (h+p) l f) := by
  have e := tri_congr_on (n+p+p)
    (fun i j k => outside (h+p) (l+p) f i j k + padTri p p 0 (outside h l f) i j k)
    (fun i j k => padTri p 0 0 (outside h (l+p) f) i j k +
      padTri 0 p 0 (outside (h+p) l f) i j k)
    (by
      intro i j k _
      simp only [slide_outside, Nat.add_zero, outside]
      by_cases w : i < h+p ∧ j < l+p
      · simp [w]
      · simp only [w, if_false]
        have hc : h+p ≤ i ∨ l+p ≤ j := by omega
        rcases hc with hc | hc
        · have eq : ∀ y z, f (i-p) y z = f i y z := by
            intro y z
            have hy := hi (i-p) y z (by omega)
            rw [Nat.sub_add_cancel (show p ≤ i by omega)] at hy
            exact hy.symm
          simp [padTri, padLine, show p ≤ i by omega, eq]
        · have eq : ∀ x z, f x (j-p) z = f x j z := by
            intro x z
            have hx := hj x (j-p) z (by omega)
            rw [Nat.sub_add_cancel (show p ≤ j by omega)] at hx
            exact hx.symm
          simp [padTri, padLine, show p ≤ j by omega, eq, Nat.add_comm])
  simp only [tri_add, tri_shift, Nat.sub_zero, Nat.add_sub_cancel] at e
  exact e

/--
For all four rectangles use the same evaluation of the third coordinate
on the largest plane. Every old third coordinate is already at least r.
-/
private theorem align (f : Nat → Nat → Nat → Nat) (p r m M a b : Nat)
    (hm : a+b+r ≤ m+1) (hM : M = m ∨ M = m+p ∨ M = m+p+p)
    (hk : ∀ i j k, r ≤ k → f i j (k+p) = f i j k) :
    triSum m f = triSum m (outside a b f) +
      rect a b (fun i j => f i j (M-(i+j+1))) := by
  apply split_tri _ _ _ _ _ (by omega)
  intro i j k hi hj he
  have hr : r ≤ k := by omega
  rcases hM with e | e | e
  · rw [show M-(i+j+1) = k by omega]
  · rw [show M-(i+j+1) = k+p by omega, hk i j k hr]
  · rw [show M-(i+j+1) = k+p+p by omega, hk i j (k+p) (by omega), hk i j k hr]

end Second

open Second in
/--
The second difference with step p equals one p × p box, starting with
the first side n satisfying h+l+r ≤ n+1. No positivity of n is needed.
-/
theorem tri_second (f : Nat → Nat → Nat → Nat) (g : Nat → Nat → Nat)
    (p h l r n : Nat) (hp : 0 < p) (hn : h+l+r ≤ n+1)
    (hi : ∀ i j k, h ≤ i → f (i+p) j k = f i j k)
    (hj : ∀ i j k, l ≤ j → f i (j+p) k = f i j k)
    (hk : ∀ i j k, r ≤ k → f i j (k+p) = f i j k)
    (hg : ∀ i j k, l ≤ j → r ≤ k → (i+j+k+1)%p=n%p → f i j k = g i j) :
    triSum (n+p+p) f + triSum n f = 2 * triSum (n+p) f + boxSum h l p g := by
  let G := fun i j => f i j (n+p+p-(i+j+1))
  have eb : boxSum h l p G = boxSum h l p g := by
    apply boxSum_congr
    intro i j _ hi' hj' hj''
    apply hg _ _ _ hj' (by omega)
    rw [show i+j+(n+p+p-(i+j+1))+1 = n+p+p by omega]
    rw [Nat.add_mod_right, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.mod_lt n hp)]
  have e0 := align f p r n (n+p+p) h l hn (Or.inr (Or.inr rfl)) hk
  have e1 := align f p r (n+p) (n+p+p) h (l+p) (by omega) (Or.inr (Or.inl rfl)) hk
  have e2 := align f p r (n+p) (n+p+p) (h+p) l (by omega) (Or.inr (Or.inl rfl)) hk
  have e3 := align f p r (n+p+p) (n+p+p) (h+p) (l+p) (by omega) (Or.inl rfl) hk
  have ec := cancel_outside f p h l n hi hj
  have er := rect_cross h l p G
  unfold G at er eb
  omega

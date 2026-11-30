import Distance
import Rectangle

namespace Cylinder

/-- An unrolled shortest arc and a monotone interval of rows. -/
structure Chart (s t W H : Nat) where
  row : Nat → Nat
  col : Nat → Nat
  row_bound : ∀ y, y ≤ H → row y < s
  col_bound : ∀ x, x ≤ W → col x < t
  row_iso : ∀ i j, i ≤ H → j ≤ H → gap (row i) (row j) = gap i j
  col_iso : ∀ i j, i ≤ W → j ≤ W → ring t (col i) (col j) = gap i j

namespace Chart
def atCell {s t W H} (B : Chart s t W H) (x y : Nat) : Vertex := (B.row y,B.col x)

theorem valid {s t W H} (B : Chart s t W H) {x y} (hx : x ≤ W) (hy : y ≤ H) :
    Inside s t (B.atCell x y) := ⟨B.row_bound _ hy,B.col_bound _ hx⟩

theorem iso {s t W H} (B : Chart s t W H) {x y X Y}
    (hx : x ≤ W) (hy : y ≤ H) (hX : X ≤ W) (hY : Y ≤ H) :
    dist t (B.atCell x y) (B.atCell X Y) = gap y Y + gap x X :=
  by
    change gap (B.row y) (B.row Y) + ring t (B.col x) (B.col X) = _
    rw [B.row_iso _ _ hy hY,B.col_iso _ _ hx hX]

theorem inject {s t W H} (B : Chart s t W H) {x y X Y}
    (hx : x ≤ W) (hy : y ≤ H) (hX : X ≤ W) (hY : Y ≤ H)
    (eq : B.atCell x y = B.atCell X Y) : x = X ∧ y = Y := by
  have h := B.iso hx hy hX hY
  rw [eq,dist_self] at h
  unfold gap at h
  omega

private def wrap (t p i : Nat) : Nat := if p+i < t then p+i else p+i-t

private theorem wrap_iso {t p W : Nat} (hp : p < t) (hw : 2*W ≤ t)
    {i j : Nat} (hi : i ≤ W) (hj : j ≤ W) :
    ring t (wrap t p i) (wrap t p j) = gap i j := by
  unfold wrap
  split <;> split <;> unfold ring gap <;> omega

private def clockwise (t p q : Nat) : Nat := if p ≤ q then q-p else t+q-p

private theorem wrap_end {t p q : Nat} (hp : p < t) (hq : q < t) :
    wrap t p (clockwise t p q) = q := by
  unfold clockwise wrap
  split <;> split <;> omega

private theorem arc {t p q : Nat} (hp : p < t) (hq : q < t) :
    ∃ W : Nat, ∃ C : Nat → Nat, C 0 = p ∧ C W = q ∧ 2*W ≤ t ∧
      (∀ i, i ≤ W → C i < t) ∧
      ∀ i j, i ≤ W → j ≤ W → ring t (C i) (C j) = gap i j := by
  by_cases h : 2*clockwise t p q ≤ t
  · refine ⟨clockwise t p q,wrap t p,by simp [wrap,hp],wrap_end hp hq,h,?_,?_⟩
    · intro i hi; unfold wrap; split <;> omega
    · intro i j hi hj; exact wrap_iso hp h hi hj
  · let W := clockwise t q p
    have hw : 2*W ≤ t := by
      simp only [W,clockwise] at h ⊢
      split at h <;> split <;> omega
    refine ⟨W,(fun i => wrap t q (W-i)),?_,?_,hw,?_,?_⟩
    · simpa [W] using (wrap_end hq hp)
    · simp [wrap,hq]
    · intro i hi; dsimp; unfold wrap; split <;> omega
    · intro i j hi hj; dsimp
      rw [wrap_iso hq hw (Nat.sub_le W i) (Nat.sub_le W j)]
      unfold gap; omega

private theorem interval {s a b : Nat} (ha : a < s) (hb : b < s) :
    ∃ H : Nat, ∃ R : Nat → Nat, R 0 = a ∧ R H = b ∧
      (∀ i, i ≤ H → R i < s) ∧
      ∀ i j, i ≤ H → j ≤ H → gap (R i) (R j) = gap i j := by
  by_cases h : a ≤ b
  · refine ⟨b-a,(fun i => a+i),by simp,by dsimp; omega,?_,?_⟩
    · intro i hi; dsimp; omega
    · intro i j hi hj; dsimp; unfold gap; omega
  · refine ⟨a-b,(fun i => a-i),by simp,by dsimp; omega,?_,?_⟩
    · intro i hi; dsimp; omega
    · intro i j hi hj; dsimp; unfold gap; omega

theorem exists_for {s t} {u v : Vertex} (hu : Inside s t u) (hv : Inside s t v) :
    ∃ W H : Nat, ∃ B : Chart s t W H,
      B.atCell 0 0 = u ∧ B.atCell W H = v ∧ 2*W ≤ t := by
  obtain ⟨W,C,c0,cW,hw,cb,ci⟩ := arc hu.2 hv.2
  obtain ⟨H,R,r0,rH,rb,ri⟩ := interval hu.1 hv.1
  exact ⟨W,H,⟨R,C,rb,cb,ri,ci⟩,Prod.ext r0 c0,Prod.ext rH cW,hw⟩

end Chart

theorem edge_of_one {s t} {u v : Vertex} (hu : Inside s t u) (hv : Inside s t v)
    (d : dist t u v = 1) : Edge t u v := by
  have h1 := hu.2
  have h2 := hv.2
  unfold dist ring gap at d
  by_cases eq : u.1 = v.1
  · exact Or.inr ⟨eq,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩

/-- Append a single edge without losing the condition on internal vertices. -/
theorem Walk.snoc {s t F z u n} (w : Walk s t F z u n) {v}
    (hv : Inside s t v) (edge : Edge t z v) (clear : n = 0 ∨ F z) :
    Walk s t F v u (n+1) := by
  induction w with
  | done h => exact .step h edge (Or.inl rfl) (.done hv)
  | @step a b k ha e safe tail ih =>
    have fz : F z := clear.resolve_left (by omega)
    apply Walk.step ha e _ (ih (Or.inr fz))
    rcases safe with zero | ok
    · subst k
      cases tail
      exact Or.inr fz
    · exact Or.inr ok

end Cylinder

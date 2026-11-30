import Cylinder

namespace Cylinder.Rect

/-- All vertices, including both endpoints, have to be clear. -/
inductive Reach (bad : Nat → Nat → Bool) (sx sy : Nat) : Nat → Nat → Prop
  | start (clear : bad sx sy = false) : Reach bad sx sy sx sy
  | right {x y} (path : Reach bad sx sy x y) (clear : bad (x+1) y = false) :
      Reach bad sx sy (x+1) y
  | up {x y} (path : Reach bad sx sy x y) (clear : bad x (y+1) = false) :
      Reach bad sx sy x (y+1)

theorem Reach.finish_clear {bad a b x y} (p : Reach bad a b x y) : bad x y = false := by
  cases p <;> assumption

theorem Reach.join {bad a b c d x y} (p : Reach bad a b c d) (q : Reach bad c d x y) :
    Reach bad a b x y := by
  induction q with
  | start _ => exact p
  | right _ h ih => exact .right ih h
  | up _ h ih => exact .up ih h

/-- Move right unless the cell ahead is occupied. In that case go up, then right. -/
def level (bad : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | x+1 => let y := level bad x; if bad (x+1) y then y+1 else y

theorem level_mono (bad : Nat → Nat → Bool) {i j : Nat} (le : i ≤ j) :
    level bad i ≤ level bad j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have step : level bad j ≤ level bad (j+1) := by
      simp only [level]; split <;> omega
    exact Nat.le_trans ih step

/-- If the two boundary rows both have obstacles, the top one must lie
    weakly to the left of the bottom one. This is exactly the needed
    consequence of the interval intersection condition. -/
structure RightConditions (bad : Nat → Nat → Bool) (W H : Nat) : Prop where
  height : 0 < H
  start : bad 0 0 = false
  overlap : ∀ i j, i ≤ W → j ≤ W → bad i 0 = true → bad j H = true → j ≤ i
  detour : ∀ x y, x < W → y < H → bad (x+1) y = true →
    bad x (y+1) = false ∧ bad (x+1) (y+1) = false

private theorem sweep {bad W H} (h : RightConditions bad W H) (x : Nat) (hx : x ≤ W) :
    level bad x ≤ H ∧ Reach bad 0 0 x (level bad x) ∧
      (level bad x = 0 ∨ ∃ i, i ≤ x ∧ bad i 0 = true) := by
  induction x with
  | zero => exact ⟨Nat.zero_le _, .start h.start, Or.inl rfl⟩
  | succ x ih =>
    obtain ⟨hb,path,first⟩ := ih (by omega)
    by_cases block : bad (x+1) (level bad x) = true
    · have room : level bad x < H := by
        by_cases eq : level bad x = H
        · have top : bad (x+1) H = true := eq ▸ block
          rcases first with zero | ⟨j,hj,bottom⟩
          · have := h.height
            omega
          · have := h.overlap j (x+1) (by omega) hx bottom top
            omega
        · omega
      obtain ⟨up,right⟩ := h.detour x _ (by omega) room block
      simp only [level,block,ite_true]
      refine ⟨by omega,.right (.up path up) right,Or.inr ?_⟩
      rcases first with zero | ⟨i,hi,bi⟩
      · exact ⟨x+1,by omega,zero ▸ block⟩
      · exact ⟨i,by omega,bi⟩
    · have clear : bad (x+1) (level bad x) = false := by
        cases eq : bad (x+1) (level bad x) <;> simp_all
      simp only [level,clear,Bool.false_eq_true,ite_false]
      refine ⟨hb,.right path clear,first.imp_right ?_⟩
      rintro ⟨i,hi,bi⟩
      exact ⟨i,by omega,bi⟩

def turned (bad : Nat → Nat → Bool) (W H x y : Nat) : Bool := bad (W-y) (H-x)

/-- A sweep in the turned rectangle gives a forward path *to* the far corner. -/
private theorem unturn {bad W H x y} (p : Reach (turned bad W H) 0 0 x y)
    (hx : x ≤ H) (hy : y ≤ W) : Reach bad (W-y) (H-x) W H := by
  induction p with
  | start h =>
    simp [turned] at h
    simpa using (Reach.start h)
  | @right x y p h ih =>
    have q := ih (by omega) hy
    have first : Reach bad (W-y) (H-(x+1)) (W-y) (H-x) := by
      have eq : H-x = (H-(x+1))+1 := by omega
      have prev : bad (W-y) (H-x) = false := p.finish_clear
      rw [eq] at prev ⊢
      exact .up (.start h) prev
    exact first.join q
  | @up x y p h ih =>
    have q := ih hx (by omega)
    have first : Reach bad (W-(y+1)) (H-x) (W-y) (H-x) := by
      have eq : W-y = (W-(y+1))+1 := by omega
      have prev : bad (W-y) (H-x) = false := p.finish_clear
      rw [eq] at prev ⊢
      exact .right (.start h) prev
    exact first.join q

private theorem fixed_aux (F : Nat → Nat) (W : Nat) (bound : ∀ x, F x ≤ W)
    (mono : ∀ {i j}, i ≤ j → F i ≤ F j) (x : Nat) (hx : x ≤ W) (up : x ≤ F x) :
    ∃ i, i ≤ W ∧ F i = i := by
  by_cases eq : F x = x
  · exact ⟨x,hx,eq⟩
  · exact fixed_aux F W bound mono (F x) (bound x) (mono up)
termination_by W - x
decreasing_by have := bound x; omega

/-- The two sweeps meet at a fixed point of a monotone map on the finite
    chain of columns. Joining their paths gives a monotone avoiding path. -/
theorem route {bad W H} (h : RightConditions bad W H)
    (r : RightConditions (turned bad W H) H W) : Reach bad 0 0 W H := by
  let F := fun x => W - level (turned bad W H) (H - level bad x)
  have mono : ∀ {i j}, i ≤ j → F i ≤ F j := by
    intro i j hij
    have h1 := level_mono bad hij
    have h2 := level_mono (turned bad W H) (show H-level bad j ≤ H-level bad i by omega)
    dsimp [F]
    omega
  obtain ⟨x,hx,eq⟩ := fixed_aux F W (fun _ => Nat.sub_le _ _) mono 0
    (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨hy,p,_⟩ := sweep h x hx
  obtain ⟨hz,q,_⟩ := sweep r (H-level bad x) (Nat.sub_le _ _)
  have back := unturn q (Nat.sub_le _ _) hz
  change W-level (turned bad W H) (H-level bad x) = x at eq
  rw [eq,show H-(H-level bad x) = level bad x by omega] at back
  exact p.join back

end Cylinder.Rect

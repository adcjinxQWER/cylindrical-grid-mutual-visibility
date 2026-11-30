import Chart

namespace Cylinder

/-- Conditions from the paper. The common row level is stored doubled,
    so that it may lie between consecutive integer rows. -/
structure Sparse (t : Nat) (M : List Vertex) (cut : Nat) : Prop where
  far : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → 3 ≤ dist t u v
  rowGap : ∀ r a b, (r,a) ∈ M → (r,b) ∈ M → a ≠ b → t < 4*ring t a b
  colTriple : ∀ a b d c, a < b → b < d → (a,c) ∈ M → (b,c) ∈ M → (d,c) ∈ M → False
  colCut : ∀ a b c, a < b → (a,c) ∈ M → (b,c) ∈ M → 2*a ≤ cut ∧ cut ≤ 2*b

namespace Chart

def blocked {s t W H} (B : Chart s t W H) (M : List Vertex) (x y : Nat) : Bool :=
  decide (B.atCell x y ∈ M ∧ B.atCell x y ≠ B.atCell 0 0 ∧ B.atCell x y ≠ B.atCell W H)

private theorem clear_internal {s t W H M} {B : Chart s t W H} {x y}
    (hx : x ≤ W) (hy : y ≤ H) (last : x < W ∨ y < H)
    (safe : B.blocked M x y = false) : x+y = 0 ∨ B.atCell x y ∉ M := by
  by_cases first : x = 0 ∧ y = 0
  · left; omega
  · right; intro h
    have src : B.atCell x y ≠ B.atCell 0 0 := fun eq =>
      first (B.inject hx hy (Nat.zero_le _) (Nat.zero_le _) eq)
    have dst : B.atCell x y ≠ B.atCell W H := by
      intro eq; have hh := B.inject hx hy (Nat.le_refl _) (Nat.le_refl _) eq; omega
    simp [blocked,h,src,dst] at safe

theorem walk_of_reach {s t W H} {B : Chart s t W H} {M : List Vertex} {x y}
    (p : Rect.Reach (B.blocked M) 0 0 x y) (hx : x ≤ W) (hy : y ≤ H) :
    Walk s t (fun z => z ∉ M) (B.atCell x y) (B.atCell 0 0) (x+y) := by
  induction p with
  | start _ => exact .done (B.valid hx hy)
  | @right x y p clear ih =>
    have hx' : x ≤ W := by omega
    have e := B.iso (X:=x+1) (Y:=y) hx' hy hx hy
    simp [gap] at e
    have path := (ih hx' hy).snoc (B.valid hx hy) (edge_of_one (B.valid hx' hy)
      (B.valid hx hy) (by omega)) (clear_internal hx' hy (Or.inl (by omega)) p.finish_clear)
    simpa only [Nat.succ_add,Nat.add_succ] using path
  | @up x y p clear ih =>
    have hy' : y ≤ H := by omega
    have e := B.iso (X:=x) (Y:=y+1) hx hy' hx hy
    simp [gap] at e
    exact (ih hx hy').snoc (B.valid hx hy) (edge_of_one (B.valid hx hy')
      (B.valid hx hy) (by omega)) (clear_internal hx hy' (Or.inr (by omega)) p.finish_clear)

private theorem level_position {s t W H} (B : Chart s t W H) {i} (hi : i ≤ H) :
    (B.row 0 ≤ B.row H → B.row i = B.row 0 + i) ∧
    (B.row H ≤ B.row 0 → B.row i + i = B.row 0) := by
  have a := B.row_iso 0 i (Nat.zero_le _) hi
  have b := B.row_iso i H hi (Nat.le_refl _)
  have c := B.row_iso 0 H (Nat.zero_le _) (Nat.le_refl _)
  unfold gap at a b c
  omega

private theorem clear_near {s t W H cut} {M : List Vertex} (B : Chart s t W H)
    (sp : Sparse t M cut) {x y X Y} (hx : x ≤ W) (hy : y ≤ H) (hX : X ≤ W) (hY : Y ≤ H)
    (ne : x ≠ X ∨ y ≠ Y) (close : gap y Y + gap x X < 3)
    (bad : B.blocked M x y = true) : B.blocked M X Y = false := by
  by_cases h : B.blocked M X Y = true
  · have b1 := (of_decide_eq_true bad).1
    have b2 := (of_decide_eq_true h).1
    have distinct : B.atCell x y ≠ B.atCell X Y := by
      intro eq; have ij := B.inject hx hy hX hY eq; rcases ne with n | n <;> simp_all
    have d := sp.far _ b1 _ b2 distinct
    rw [B.iso hx hy hX hY] at d
    omega
  · cases q : B.blocked M X Y <;> simp_all

private theorem row_outer {s t W H cut M} (B : Chart s t W H) (sp : Sparse t M cut)
    (src : B.atCell 0 0 ∈ M) (dst : B.atCell W H ∈ M) (width : 2*W ≤ t)
    {i j} (hi : i ≤ W) (hj : j ≤ W)
    (bi : B.blocked M i 0 = true) (bj : B.blocked M j H = true) : j ≤ i := by
  obtain ⟨mi,ni,_⟩ := of_decide_eq_true bi
  obtain ⟨mj,_,nj⟩ := of_decide_eq_true bj
  have n1 : B.col 0 ≠ B.col i := fun h => ni (Prod.ext rfl h.symm)
  have n2 : B.col j ≠ B.col W := fun h => nj (Prod.ext rfl h)
  have d1 := sp.rowGap _ _ _ src mi n1
  have d2 := sp.rowGap _ _ _ mj dst n2
  rw [B.col_iso _ _ (Nat.zero_le _) hi] at d1
  rw [B.col_iso _ _ hj (Nat.le_refl _)] at d2
  unfold gap at d1 d2
  omega

private theorem col_outer {s t W H cut M} (B : Chart s t W H) (sp : Sparse t M cut)
    (src : B.atCell 0 0 ∈ M) (dst : B.atCell W H ∈ M) {i j} (hi : i ≤ H) (hj : j ≤ H)
    (bi : B.blocked M 0 i = true) (bj : B.blocked M W j = true) : j ≤ i := by
  obtain ⟨mi,ni,_⟩ := of_decide_eq_true bi
  obtain ⟨mj,_,nj⟩ := of_decide_eq_true bj
  have ne1 : B.row 0 ≠ B.row i := fun h => ni (Prod.ext h.symm rfl)
  have ne2 : B.row j ≠ B.row H := fun h => nj (Prod.ext h rfl)
  have pi := B.level_position hi
  have pj := B.level_position hj
  have pe := B.level_position (Nat.le_refl H)
  by_cases ord : B.row 0 ≤ B.row H
  · have a := pi.1 ord; have b := pj.1 ord; have c := pe.1 ord
    have d1 := sp.colCut _ _ _ (by omega) src mi
    have d2 := sp.colCut _ _ _ (by omega) mj dst
    omega
  · have ord' : B.row H ≤ B.row 0 := by omega
    have a := pi.2 ord'; have b := pj.2 ord'; have c := pe.2 ord'
    have d1 := sp.colCut _ _ _ (by omega) mi src
    have d2 := sp.colCut _ _ _ (by omega) dst mj
    omega

private theorem path_box {s t W H cut M} (B : Chart s t W H) (sp : Sparse t M cut)
    (src : B.atCell 0 0 ∈ M) (dst : B.atCell W H ∈ M) (width : 2*W ≤ t)
    (wpos : 0 < W) (hpos : 0 < H) : Rect.Reach (B.blocked M) 0 0 W H := by
  apply Rect.route
  · refine ⟨hpos,by simp [blocked],fun _ _ hi hj => row_outer B sp src dst width hi hj,?_⟩
    intro x y hx hy bad
    constructor
    · exact clear_near B sp (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (by unfold gap; omega) bad
    · exact clear_near B sp (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (by unfold gap; omega) bad
  · refine ⟨wpos,by simp [Rect.turned,blocked],?_,?_⟩
    · intro i j hi hj bot top
      simp only [Rect.turned,Nat.sub_zero,Nat.sub_self] at bot top
      have h := col_outer B sp src dst (Nat.sub_le H j) (Nat.sub_le H i) top bot
      omega
    · intro x y hx hy bad
      simp only [Rect.turned] at bad ⊢
      constructor
      · exact clear_near B sp (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (by unfold gap; omega) bad
      · exact clear_near B sp (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (by unfold gap; omega) bad

private theorem row_line {s t W cut M} (B : Chart s t W 0) (sp : Sparse t M cut)
    (src : B.atCell 0 0 ∈ M) (dst : B.atCell W 0 ∈ M) (width : 2*W ≤ t)
    (x : Nat) (hx : x ≤ W) : Rect.Reach (B.blocked M) 0 0 x 0 := by
  induction x with
  | zero => exact .start (by simp [blocked])
  | succ x ih =>
    apply Rect.Reach.right (ih (by omega))
    cases b : B.blocked M (x+1) 0 with
    | false => rfl
    | true =>
      obtain ⟨m,ns,nd⟩ := of_decide_eq_true b
      have h1 := sp.rowGap _ _ _ src m (fun e => ns (Prod.ext rfl e.symm))
      have h2 := sp.rowGap _ _ _ m dst (fun e => nd (Prod.ext rfl e))
      rw [B.col_iso _ _ (Nat.zero_le _) hx] at h1
      rw [B.col_iso _ _ hx (Nat.le_refl _)] at h2
      unfold gap at h1 h2
      omega

private theorem col_line {s t H cut M} (B : Chart s t 0 H) (sp : Sparse t M cut)
    (src : B.atCell 0 0 ∈ M) (dst : B.atCell 0 H ∈ M)
    (y : Nat) (hy : y ≤ H) : Rect.Reach (B.blocked M) 0 0 0 y := by
  induction y with
  | zero => exact .start (by simp [blocked])
  | succ y ih =>
    apply Rect.Reach.up (ih (by omega))
    cases b : B.blocked M 0 (y+1) with
    | false => rfl
    | true =>
      obtain ⟨m,ns,nd⟩ := of_decide_eq_true b
      have ne1 : B.row 0 ≠ B.row (y+1) := fun e => ns (Prod.ext e.symm rfl)
      have ne2 : B.row (y+1) ≠ B.row H := fun e => nd (Prod.ext e rfl)
      have q := B.level_position hy
      have p := B.level_position (Nat.le_refl H)
      by_cases ord : B.row 0 ≤ B.row H
      · have a := q.1 ord; have c := p.1 ord
        exact False.elim (sp.colTriple _ _ _ _ (by omega) (by omega) src m dst)
      · have ord' : B.row H ≤ B.row 0 := by omega
        have a := q.2 ord'; have c := p.2 ord'
        exact False.elim (sp.colTriple _ _ _ _ (by omega) (by omega) dst m src)

end Chart

/-- The paper's cylinder criterion, proved here without an external axiom. -/
theorem sparse_mutual {s t cut} {M : List Vertex} (sp : Sparse t M cut)
    (nd : M.Nodup) (bounds : ∀ u ∈ M, Inside s t u) : Mutual s t M := by
  refine ⟨nd,bounds,?_⟩
  intro u hu v hv _
  obtain ⟨W,H,B,src,dst,hw⟩ := Chart.exists_for (bounds _ hu) (bounds _ hv)
  subst u; subst v
  have route : Rect.Reach (B.blocked M) 0 0 W H := by
    cases W with
    | zero => exact B.col_line sp hu hv _ (Nat.le_refl _)
    | succ W =>
      cases H with
      | zero => exact B.row_line sp hu hv hw _ (Nat.le_refl _)
      | succ H => exact B.path_box sp hu hv hw (by omega) (by omega)
  have w := Chart.walk_of_reach route (Nat.le_refl _) (Nat.le_refl _)
  have metric := B.iso (Nat.zero_le W) (Nat.zero_le H) (Nat.le_refl W) (Nat.le_refl H)
  apply visible_of_dist_walk
  have eq : dist t (B.atCell 0 0) (B.atCell W H) = W+H := by
    simp [gap] at metric
    omega
  rw [eq]
  exact w

end Cylinder

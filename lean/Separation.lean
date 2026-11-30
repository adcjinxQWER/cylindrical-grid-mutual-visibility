import Distance

namespace Cylinder

private theorem Walk.at_zero {s t F z u n} (w : Walk s t F z u n) (h : n = 0) :
    u = z := by
  cases w with
  | done _ => rfl
  | step _ _ _ _ => omega

/-- A separator invariant which is preserved by every admissible geodesic step
    holds at the endpoint of an obstacle-avoiding geodesic. -/
private theorem Walk.propagate {s t F z u n} (w : Walk s t F z u n)
    (hn : n = dist t u z) (P : Vertex → Prop) (start : P u)
    (keep : ∀ a b, P a → Inside s t a → Inside s t b → Edge t a b →
      dist t a z = dist t b z + 1 → (b = z ∨ F b) → P b) : P z := by
  induction w with
  | done _ => exact start
  | @step a b k ha e clear tail ih =>
    have hl := tail.lower
    have he := edge_lower ha tail.start_inside tail.finish_inside e
    have hk : k = dist t b z := by omega
    have hd : dist t a z = dist t b z + 1 := by omega
    have hc := clear.imp_left tail.at_zero
    exact ih hk (keep _ _ start ha tail.start_inside e hd hc)

theorem no_three_col {s t M c a b d} (hm : Mutual s t M)
    (hab : a < b) (hbd : b < d) (ma : (a,c) ∈ M) (mb : (b,c) ∈ M)
    (md : (d,c) ∈ M) : False := by
  have ne : (a,c) ≠ (d,c) := by intro h; have h' := congrArg Prod.fst h; dsimp at h'; omega
  have w := (visible_iff (hm.2.1 _ ma) (hm.2.1 _ md)).mp (hm.2.2 _ ma _ md ne)
  have out := w.propagate rfl (fun p => p.2 = c ∧ p.1 < b) ⟨rfl,hab⟩ (by
    intro p q hprev _ _ e hd allowed
    rcases hprev with ⟨hpc, hpb⟩
    rcases e with ⟨hc, hv⟩ | ⟨hr, _⟩
    · have hqc : q.2 = c := hc.symm.trans hpc
      refine ⟨hqc, ?_⟩
      have hqb : q.1 ≤ b := by rcases hv with h | h <;> omega
      by_cases heq : q.1 = b
      · have hqm : q = (b,c) := Prod.ext heq hqc
        rcases allowed with hg | hf
        · have h := congrArg Prod.fst (hqm.symm.trans hg)
          dsimp at h
          omega
        · exact False.elim (hf (hqm ▸ mb))
      · omega
    · simp only [dist, hpc, Prod.snd, Prod.fst, hr] at hd
      simp [ring, gap] at hd
      omega)
  exact (by dsimp at out; omega)

theorem no_four_row {s t M r a b c d} (hm : Mutual s t M)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (ma : (r,a) ∈ M)
    (mb : (r,b) ∈ M) (mc : (r,c) ∈ M) (md : (r,d) ∈ M) : False := by
  have ne : (r,a) ≠ (r,c) := by intro h; have h' := congrArg Prod.snd h; dsimp at h'; omega
  have w := (visible_iff (hm.2.1 _ ma) (hm.2.1 _ mc)).mp (hm.2.2 _ ma _ mc ne)
  have hp := (hm.2.1 _ md).2
  change d < t at hp
  have out := w.propagate rfl (fun p => p.1 = r ∧ (p.2 < b ∨ d < p.2))
    ⟨rfl, Or.inl hab⟩ (by
    intro p q hprev vp vq e hd allowed
    rcases hprev with ⟨hpr, hpos⟩
    rcases e with ⟨hc, _⟩ | ⟨hr, he⟩
    · simp only [dist, hpr, Prod.fst, Prod.snd, hc] at hd
      simp [gap] at hd
      omega
    · have hqr : q.1 = r := hr.symm.trans hpr
      refine ⟨hqr, ?_⟩
      have havoid : q.2 ≠ b ∧ q.2 ≠ d := by
        rcases allowed with hg | hf
        · subst q
          dsimp
          omega
        · exact ⟨fun h => hf ((Prod.ext hqr h : q = (r,b)) ▸ mb),
                 fun h => hf ((Prod.ext hqr h : q = (r,d)) ▸ md)⟩
      have hpt := vp.2
      have hqt := vq.2
      rcases he with h | h | ⟨h,h'⟩ | ⟨h,h'⟩ <;> omega)
  dsimp at out
  omega

end Cylinder

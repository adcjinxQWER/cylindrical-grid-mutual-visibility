import Cylinder

namespace Cylinder

private theorem horiz_toward {t x z : Nat} (hx : x < t) (hz : z < t) (hn : x ≠ z) :
    ∃ y, y < t ∧ (x + 1 = y ∨ y + 1 = x ∨ (x = 0 ∧ y + 1 = t) ∨ (y = 0 ∧ x + 1 = t)) ∧
      ring t x z = ring t y z + 1 := by
  unfold ring gap
  by_cases hl : x < z
  · by_cases hs : 2 * (z - x) ≤ t
    · exact ⟨x + 1, by omega, Or.inl rfl, by omega⟩
    · by_cases h0 : x = 0
      · exact ⟨t - 1, by omega, Or.inr (Or.inr (Or.inl ⟨h0, by omega⟩)), by omega⟩
      · exact ⟨x - 1, by omega, Or.inr (Or.inl (by omega)), by omega⟩
  · by_cases hs : 2 * (x - z) ≤ t
    · exact ⟨x - 1, by omega, Or.inr (Or.inl (by omega)), by omega⟩
    · by_cases hlast : x + 1 = t
      · exact ⟨0, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, hlast⟩)), by omega⟩
      · exact ⟨x + 1, by omega, Or.inl rfl, by omega⟩

private theorem toward {s t : Nat} {u z : Vertex} (hu : Inside s t u)
    (hz : Inside s t z) (hn : u ≠ z) :
    ∃ v, Inside s t v ∧ Edge t u v ∧ dist t u z = dist t v z + 1 := by
  obtain ⟨a, x⟩ := u
  obtain ⟨b, y⟩ := z
  rcases hu with ⟨ha, hx⟩
  rcases hz with ⟨hb, hy⟩
  change a < s at ha
  change b < s at hb
  change x < t at hx
  change y < t at hy
  by_cases h : a < b
  · refine ⟨(a+1,x), ⟨by omega, hx⟩, Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
    simp only [dist, gap, Prod.fst, Prod.snd]
    omega
  · by_cases h' : b < a
    · refine ⟨(a-1,x), ⟨by omega, hx⟩, Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
      simp only [dist, gap, Prod.fst, Prod.snd]
      omega
    · have hab : a = b := by omega
      subst b
      have hxy : x ≠ y := by intro e; subst y; exact hn rfl
      obtain ⟨c, hc, he, hd⟩ := horiz_toward hx hy hxy
      exact ⟨(a,c), ⟨ha,hc⟩, Or.inr ⟨rfl,he⟩, by simp [dist, gap, hd]⟩

theorem metric_realized {s t : Nat} {u z : Vertex}
    (hu : Inside s t u) (hz : Inside s t z) :
    Walk s t (fun _ => True) z u (dist t u z) := by
  generalize hn : dist t u z = n
  induction n generalizing u with
  | zero =>
    by_cases eq : u = z
    · subst u
      exact .done hz
    · obtain ⟨v, _, _, h⟩ := toward hu hz eq
      omega
  | succ n ih =>
    have ne : u ≠ z := by
      intro h
      subst u
      simp at hn
    obtain ⟨v, hv, he, hd⟩ := toward hu hz ne
    exact .step hu he (Or.inr trivial) (ih hv (by omega))

theorem visible_iff {s t M u v} (hu : Inside s t u) (hv : Inside s t v) :
    Visible s t M u v ↔ Walk s t (fun x => ¬ M x) v u (dist t u v) := by
  constructor
  · rintro ⟨n, w, hmin⟩
    have hi := hmin _ (metric_realized hu hv)
    have le := w.lower
    have hn : n = dist t u v := by omega
    exact hn ▸ w
  · exact visible_of_dist_walk

/-- Any shortest walk stays between the rows of its endpoints.
    Consequently its height may be changed to any height containing them. -/
theorem Walk.resize {s t F z u n} (w : Walk s t F z u n) (hs : n = dist t u z)
    {s' : Nat} (hu : u.1 < s') (hz : z.1 < s') : Walk s' t F z u n := by
  induction w with
  | done h => exact .done ⟨hz,h.2⟩
  | @step a b k ha e clear tail ih =>
    have hl := tail.lower
    have he := edge_lower ha tail.start_inside tail.finish_inside e
    have hk : k = dist t b z := by omega
    have hd : dist t a z = dist t b z + 1 := by omega
    have hrow : b.1 < s' := by
      rcases e with ⟨hc, hv⟩ | ⟨hr, _⟩
      · simp only [dist, hc, gap] at hd
        rcases hv with hv | hv <;> omega
      · omega
    exact .step ⟨hu,ha.2⟩ e clear (ih hk hrow)

theorem mutual_restrict {s t : Nat} {M L : List Vertex} (h : Mutual s t M)
    (sub : ∀ u ∈ L, u ∈ M) (uniq : L.Nodup) {s' : Nat}
    (bounds : ∀ u ∈ L, u.1 < s') : Mutual s' t L := by
  refine ⟨uniq, fun u hu => ⟨bounds u hu,(h.2.1 u (sub u hu)).2⟩, ?_⟩
  intro u hu v hv huv
  have p := (visible_iff (h.2.1 u (sub u hu)) (h.2.1 v (sub v hv))).mp
    (h.2.2 u (sub u hu) v (sub v hv) huv)
  apply visible_of_dist_walk
  exact (p.resize rfl (bounds u hu) (bounds v hv)).weaken (fun x hx hxl => hx (sub x hxl))

end Cylinder

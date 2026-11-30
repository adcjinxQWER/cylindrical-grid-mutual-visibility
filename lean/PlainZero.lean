import Bands

namespace Cylinder.Layout.PlainZero

/- The row order and positions below follow Tables 1 and 2 of the manuscript.
   All estimates in this module are quantified over k ≥ 6. -/
def rows (k i : Nat) : List Nat :=
  if i < k then Band.b0.cols k (label k i) else
  Band.b0.cols k (label k (i-(k)))

private def side (k i _c : Nat) : Bool := if i < k then true else false

private theorem placement {k i c : Nat} (hi : i < (2*k)) (hc : c ∈ rows k i) :
    (∃ a : Nat, a < k ∧ i = a ∧ c ∈ Band.b0.cols k (label k a)) ∨
    (∃ a : Nat, a < k ∧ i = ((k)+a) ∧ c ∈ Band.b0.cols k (label k a)) := by
  unfold rows at hc
  split at hc
  · exact Or.inl (⟨i,by omega,by omega,hc⟩)
  · exact Or.inr (⟨(i-(k)),by omega,by omega,hc⟩)

private theorem row_facts {k i : Nat} (hk : 6 ≤ k) (hi : i < (2*k)) :
    (rows k i).Nodup ∧ (∀ c ∈ rows k i, c < (3*k+0)) ∧
    (∀ c ∈ rows k i, ∀ d ∈ rows k i, c ≠ d → (3*k+0) < 4*ring (3*k+0) c d) := by
  unfold rows
  split
  · have hz := label_bound hk (show i < k by omega)
    refine ⟨Band.unique _ hk,?_,?_⟩
    · intro c hc; exact Band.bound Band.b0 hk hz hc
    · intro c hc d hd ne; exact Band.separated Band.b0 hk hz hc hd ne
  · have hz := label_bound hk (show (i-(k)) < k by omega)
    refine ⟨Band.unique _ hk,?_,?_⟩
    · intro c hc; exact Band.bound Band.b0 hk hz hc
    · intro c hc d hd ne; exact Band.separated Band.b0 hk hz hc hd ne

private theorem pair_1_1 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = a) (hc : c ∈ Band.b0.cols k (label k a))
    (hb : b < k) (ej : j = b) (hd : d ∈ Band.b0.cols k (label k b)) :
    PairOK (3*k+0) (2*k-1) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.b0 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b0 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b0 za zb hc hd)
    omega

private theorem pair_1_2 {k i j c d a b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ha : a < k) (ei : i = a) (hc : c ∈ Band.b0.cols k (label k a))
    (hb : b < k) (ej : j = ((k)+b)) (hd : d ∈ Band.b0.cols k (label k b)) :
    PairOK (3*k+0) (2*k-1) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.b0 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b0 za zb hc hd)
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_2_2 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = ((k)+a)) (hc : c ∈ Band.b0.cols k (label k a))
    (hb : b < k) (ej : j = ((k)+b)) (hd : d ∈ Band.b0.cols k (label k b)) :
    PairOK (3*k+0) (2*k-1) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.b0 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b0 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b0 za zb hc hd)
    omega

private theorem pair_facts {k : Nat} (hk : 6 ≤ k) (i j : Nat) (lt : i < j) (hj : j < (2*k))
    (c : Nat) (hc : c ∈ rows k i) (d : Nat) (hd : d ∈ rows k j) :
    PairOK (3*k+0) (2*k-1) (side k) i j c d := by
  rcases placement (by omega : i < (2*k)) hc with ⟨a,ha,ea,pa⟩ | ⟨a,ha,ea,pa⟩
  · rcases placement hj hd with ⟨b,hb,eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exact pair_1_1 hk lt ha ea pa hb eb pb
    · exact pair_1_2 hk lt ha ea pa hb eb pb
  · rcases placement hj hd with ⟨b,hb,eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exact pair_2_2 hk lt ha ea pa hb eb pb

theorem mutual_layout {k : Nat} (hk : 6 ≤ k) :
    Mutual (2*k) (3*k+0) (board (rows k) (2*k)) :=
  row_certificate (width := by omega) (cut := 2*k-1) (side := side k)
    (fun i hi => ⟨(row_facts hk hi).1,(row_facts hk hi).2.1⟩)
    (fun i hi => (row_facts hk hi).2.2) (pair_facts hk)

theorem sizes {k i : Nat} (hi : i < (2*k)) :
    (rows k i).length = if i = 2*k then 3 else 3 := by
  unfold rows
  split
  · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
  · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega

end Cylinder.Layout.PlainZero

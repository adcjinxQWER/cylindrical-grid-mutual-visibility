import Bands

namespace Cylinder.Layout.JoinedOne

/- The row order and positions below follow Tables 1 and 2 of the manuscript.
   All estimates in this module are quantified over k ≥ 6. -/
def rows (k i : Nat) : List Nat :=
  if i < k then Band.a1.cols k (label k i) else
  if i = k then mid1 k else
  Band.b1.cols k (label k (i-(k+1)))

private def side (k i c : Nat) : Bool := if i < k ∨ (i=k ∧ c=k) then true else false

private theorem placement {k i c : Nat} (hi : i < (2*k+1)) (hc : c ∈ rows k i) :
    (∃ a : Nat, a < k ∧ i = a ∧ c ∈ Band.a1.cols k (label k a)) ∨
    (i = k ∧ c ∈ mid1 k) ∨
    (∃ a : Nat, a < k ∧ i = ((k+1)+a) ∧ c ∈ Band.b1.cols k (label k a)) := by
  unfold rows at hc
  split at hc
  · exact Or.inl (⟨i,by omega,by omega,hc⟩)
  · split at hc
    · exact Or.inr (Or.inl (⟨by omega,hc⟩))
    · exact Or.inr (Or.inr (⟨(i-(k+1)),by omega,by omega,hc⟩))

private theorem row_facts {k i : Nat} (hk : 6 ≤ k) (hi : i < (2*k+1)) :
    (rows k i).Nodup ∧ (∀ c ∈ rows k i, c < (3*k+1)) ∧
    (∀ c ∈ rows k i, ∀ d ∈ rows k i, c ≠ d → (3*k+1) < 4*ring (3*k+1) c d) := by
  unfold rows
  split
  · have hz := label_bound hk (show i < k by omega)
    refine ⟨Band.unique _ hk,?_,?_⟩
    · intro c hc; exact Band.bound Band.a1 hk hz hc
    · intro c hc d hd ne; exact Band.separated Band.a1 hk hz hc hd ne
  · split
    · refine ⟨by simp [mid1] <;> omega,?_,?_⟩
      · intro c hc; simp [mid1] at hc; omega
      · intro c hc d hd ne; simp [mid1] at hc hd; unfold ring gap; omega
    · have hz := label_bound hk (show (i-(k+1)) < k by omega)
      refine ⟨Band.unique _ hk,?_,?_⟩
      · intro c hc; exact Band.bound Band.b1 hk hz hc
      · intro c hc d hd ne; exact Band.separated Band.b1 hk hz hc hd ne

private theorem pair_1_1 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = a) (hc : c ∈ Band.a1.cols k (label k a))
    (hb : b < k) (ej : j = b) (hd : d ∈ Band.a1.cols k (label k b)) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.a1 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.a1 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.a1 za zb hc hd)
    omega

private theorem pair_1_2 {k i j c d a : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ha : a < k) (ei : i = a) (hc : c ∈ Band.a1.cols k (label k a))
    (ej : j = k) (hd : d ∈ mid1 k) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  have za := label_bound hk ha
  constructor
  · intro near
    have af := (label_ends hk ha).2.2.1 (show a+1=k by omega) 
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold ring gap
    omega
  · intro near equal; subst d
    have af := (label_ends hk ha).2.2.2 (show a+2=k by omega) 
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_1_3 {k i j c d a b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ha : a < k) (ei : i = a) (hc : c ∈ Band.a1.cols k (label k a))
    (hb : b < k) (ej : j = ((k+1)+b)) (hd : d ∈ Band.b1.cols k (label k b)) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    omega
  · intro near equal; subst d
    have af := (label_ends hk ha).2.2.1 (show a+1=k by omega) 
    have bf := (label_ends hk hb).1 (show b=0 by omega)
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_2_3 {k i j c d b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ei : i = k) (hc : c ∈ mid1 k)
    (hb : b < k) (ej : j = ((k+1)+b)) (hd : d ∈ Band.b1.cols k (label k b)) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  have zb := label_bound hk hb
  constructor
  · intro near
    have bf := (label_ends hk hb).1 (show b=0 by omega)
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold ring gap
    omega
  · intro near equal; subst d
    have bf := (label_ends hk hb).2.1 (show b=1 by omega)
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_3_3 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = ((k+1)+a)) (hc : c ∈ Band.b1.cols k (label k a))
    (hb : b < k) (ej : j = ((k+1)+b)) (hd : d ∈ Band.b1.cols k (label k b)) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.b1 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b1 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b1 za zb hc hd)
    omega

private theorem pair_facts {k : Nat} (hk : 6 ≤ k) (i j : Nat) (lt : i < j) (hj : j < (2*k+1))
    (c : Nat) (hc : c ∈ rows k i) (d : Nat) (hd : d ∈ rows k j) :
    PairOK (3*k+1) (2*k) (side k) i j c d := by
  rcases placement (by omega : i < (2*k+1)) hc with ⟨a,ha,ea,pa⟩ | ⟨ea,pa⟩ | ⟨a,ha,ea,pa⟩
  · rcases placement hj hd with ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exact pair_1_1 hk lt ha ea pa hb eb pb
    · exact pair_1_2 hk lt ha ea pa eb pb
    · exact pair_1_3 hk lt ha ea pa hb eb pb
  · rcases placement hj hd with ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exfalso; omega
    · exact pair_2_3 hk lt ea pa hb eb pb
  · rcases placement hj hd with ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exfalso; omega
    · exact pair_3_3 hk lt ha ea pa hb eb pb

theorem mutual_layout {k : Nat} (hk : 6 ≤ k) :
    Mutual (2*k+1) (3*k+1) (board (rows k) (2*k+1)) :=
  row_certificate (width := by omega) (cut := 2*k) (side := side k)
    (fun i hi => ⟨(row_facts hk hi).1,(row_facts hk hi).2.1⟩)
    (fun i hi => (row_facts hk hi).2.2) (pair_facts hk)

theorem sizes {k i : Nat} (_hi : i < (2*k+1)) :
    (rows k i).length = if i = k then 2 else 3 := by
  unfold rows
  split
  · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
  · split
    · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
    · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega

end Cylinder.Layout.JoinedOne

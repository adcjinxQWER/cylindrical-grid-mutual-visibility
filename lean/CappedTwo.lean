import Bands

namespace Cylinder.Layout.CappedTwo

/- The row order and positions below follow Tables 1 and 2 of the manuscript.
   All estimates in this module are quantified over k ≥ 6. -/
def rows (k i : Nat) : List Nat :=
  if i = 0 then cap2 k else
  if i < k+1 then Band.a2.cols k (label k (i-(1))) else
  if i = k+1 then mid2 k else
  Band.b2.cols k (label k (i-(k+2)))

private def side (k i c : Nat) : Bool := if i < k+1 ∨ (i=k+1 ∧ c=0) then true else false

private theorem placement {k i c : Nat} (hi : i < (2*k+2)) (hc : c ∈ rows k i) :
    (i = 0 ∧ c ∈ cap2 k) ∨
    (∃ a : Nat, a < k ∧ i = ((1)+a) ∧ c ∈ Band.a2.cols k (label k a)) ∨
    (i = k+1 ∧ c ∈ mid2 k) ∨
    (∃ a : Nat, a < k ∧ i = ((k+2)+a) ∧ c ∈ Band.b2.cols k (label k a)) := by
  unfold rows at hc
  split at hc
  · exact Or.inl (⟨by omega,hc⟩)
  · split at hc
    · exact Or.inr (Or.inl (⟨(i-(1)),by omega,by omega,hc⟩))
    · split at hc
      · exact Or.inr (Or.inr (Or.inl (⟨by omega,hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (⟨(i-(k+2)),by omega,by omega,hc⟩)))

private theorem row_facts {k i : Nat} (hk : 6 ≤ k) (hi : i < (2*k+2)) :
    (rows k i).Nodup ∧ (∀ c ∈ rows k i, c < (3*k+2)) ∧
    (∀ c ∈ rows k i, ∀ d ∈ rows k i, c ≠ d → (3*k+2) < 4*ring (3*k+2) c d) := by
  unfold rows
  split
  · refine ⟨by simp [cap2] <;> omega,?_,?_⟩
    · intro c hc; simp [cap2] at hc; omega
    · intro c hc d hd ne; simp [cap2] at hc hd; unfold ring gap; omega
  · split
    · have hz := label_bound hk (show (i-(1)) < k by omega)
      refine ⟨Band.unique _ hk,?_,?_⟩
      · intro c hc; exact Band.bound Band.a2 hk hz hc
      · intro c hc d hd ne; exact Band.separated Band.a2 hk hz hc hd ne
    · split
      · refine ⟨by simp [mid2] <;> omega,?_,?_⟩
        · intro c hc; simp [mid2] at hc; omega
        · intro c hc d hd ne; simp [mid2] at hc hd; unfold ring gap; omega
      · have hz := label_bound hk (show (i-(k+2)) < k by omega)
        refine ⟨Band.unique _ hk,?_,?_⟩
        · intro c hc; exact Band.bound Band.b2 hk hz hc
        · intro c hc d hd ne; exact Band.separated Band.b2 hk hz hc hd ne

private theorem pair_1_2 {k i j c d b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ei : i = 0) (hc : c ∈ cap2 k)
    (hb : b < k) (ej : j = ((1)+b)) (hd : d ∈ Band.a2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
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

private theorem pair_1_3 {k i j c d : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ei : i = 0) (hc : c ∈ cap2 k)
    (ej : j = k+1) (hd : d ∈ mid2 k) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
  constructor
  · intro near
    omega
  · intro near equal; subst d
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_1_4 {k i j c d b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ei : i = 0) (_hc : c ∈ cap2 k)
    (hb : b < k) (ej : j = ((k+2)+b)) (hd : d ∈ Band.b2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
  have zb := label_bound hk hb
  constructor
  · intro near
    omega
  · intro near equal; subst d
    omega
  · intro equal; subst d
    simp [Band.cols,mid1,mid2,cap2] at _hc hd
    unfold side
    split <;> split <;> simp <;> omega

private theorem pair_2_2 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = ((1)+a)) (hc : c ∈ Band.a2.cols k (label k a))
    (hb : b < k) (ej : j = ((1)+b)) (hd : d ∈ Band.a2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.a2 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.a2 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.a2 za zb hc hd)
    omega

private theorem pair_2_3 {k i j c d a : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ha : a < k) (ei : i = ((1)+a)) (hc : c ∈ Band.a2.cols k (label k a))
    (ej : j = k+1) (hd : d ∈ mid2 k) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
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

private theorem pair_2_4 {k i j c d a b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ha : a < k) (ei : i = ((1)+a)) (hc : c ∈ Band.a2.cols k (label k a))
    (hb : b < k) (ej : j = ((k+2)+b)) (hd : d ∈ Band.b2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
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

private theorem pair_3_4 {k i j c d b : Nat} (hk : 6 ≤ k) (_lt : i < j)
    (ei : i = k+1) (hc : c ∈ mid2 k)
    (hb : b < k) (ej : j = ((k+2)+b)) (hd : d ∈ Band.b2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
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

private theorem pair_4_4 {k i j c d a b : Nat} (hk : 6 ≤ k) (lt : i < j)
    (ha : a < k) (ei : i = ((k+2)+a)) (hc : c ∈ Band.b2.cols k (label k a))
    (hb : b < k) (ej : j = ((k+2)+b)) (hd : d ∈ Band.b2.cols k (label k b)) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
  have za := label_bound hk ha
  have zb := label_bound hk hb
  constructor
  · intro near
    have adj : a+1=b ∨ (a+1=k ∧ b=0) := by omega
    obtain ⟨lo,hi⟩ := label_adj hk ha hb adj
    exact Band.neighbors Band.b2 hk za zb hc hd lo hi
  · intro near equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b2 za zb hc hd)
    omega
  · intro equal; subst d
    have eq := label_inj hk ha hb (Band.owner Band.b2 za zb hc hd)
    omega

private theorem pair_facts {k : Nat} (hk : 6 ≤ k) (i j : Nat) (lt : i < j) (hj : j < (2*k+2))
    (c : Nat) (hc : c ∈ rows k i) (d : Nat) (hd : d ∈ rows k j) :
    PairOK (3*k+2) (2*(k+1)) (side k) i j c d := by
  rcases placement (by omega : i < (2*k+2)) hc with ⟨ea,pa⟩ | ⟨a,ha,ea,pa⟩ | ⟨ea,pa⟩ | ⟨a,ha,ea,pa⟩
  · rcases placement hj hd with ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exact pair_1_2 hk lt ea pa hb eb pb
    · exact pair_1_3 hk lt ea pa eb pb
    · exact pair_1_4 hk lt ea pa hb eb pb
  · rcases placement hj hd with ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exact pair_2_2 hk lt ha ea pa hb eb pb
    · exact pair_2_3 hk lt ha ea pa eb pb
    · exact pair_2_4 hk lt ha ea pa hb eb pb
  · rcases placement hj hd with ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact pair_3_4 hk lt ea pa hb eb pb
  · rcases placement hj hd with ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩ | ⟨eb,pb⟩ | ⟨b,hb,eb,pb⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact pair_4_4 hk lt ha ea pa hb eb pb

theorem mutual_layout {k : Nat} (hk : 6 ≤ k) :
    Mutual (2*k+2) (3*k+2) (board (rows k) (2*k+2)) :=
  row_certificate (width := by omega) (cut := 2*(k+1)) (side := side k)
    (fun i hi => ⟨(row_facts hk hi).1,(row_facts hk hi).2.1⟩)
    (fun i hi => (row_facts hk hi).2.2) (pair_facts hk)

theorem sizes {k i : Nat} (_hi : i < (2*k+2)) :
    (rows k i).length = if i = 0 then 1 else 3 := by
  unfold rows
  split
  · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
  · split
    · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
    · split
      · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega
      · simp only [Band.count,mid1,mid2,cap2,List.length_cons,List.length_nil] <;> (try split) <;> omega

end Cylinder.Layout.CappedTwo

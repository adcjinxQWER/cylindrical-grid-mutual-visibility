import Layout

namespace Cylinder.Layout

inductive Band | b0 | b1 | a1 | b2 | a2

def Band.r : Band → Nat
  | .b0 => 0
  | .b1 | .a1 => 1
  | .b2 | .a2 => 2

def Band.cols (g : Band) (k z : Nat) : List Nat :=
  match g with
  | .b0 | .b1 => [z,z+k,z+2*k]
  | .a1 => [z,z+k+1,z+2*k+1]
  | .b2 => [z,z+k+1,z+2*k+2]
  | .a2 => [z+1,z+k+1,z+2*k+2]

def mid1 (k : Nat) := [k,3*k]
def mid2 (k : Nat) := [0,k,2*k+1]
def cap2 (k : Nat) := [2*k+1]

theorem Band.count (g : Band) (k z : Nat) : (g.cols k z).length = 3 := by cases g <;> rfl

theorem Band.unique (g : Band) {k z : Nat} (hk : 6 ≤ k) : (g.cols k z).Nodup := by
  cases g <;> simp [Band.cols] <;> omega

theorem Band.bound (g : Band) {k z c : Nat} (hk : 6 ≤ k) (hz : z < k) (hc : c ∈ g.cols k z) :
    c < 3*k+g.r := by
  cases g <;> simp [Band.cols,Band.r] at hc ⊢ <;> omega

theorem Band.separated (g : Band) {k z c d : Nat} (hk : 6 ≤ k) (hz : z < k)
    (hc : c ∈ g.cols k z) (hd : d ∈ g.cols k z) (ne : c ≠ d) :
    3*k+g.r < 4*ring (3*k+g.r) c d := by
  cases g <;> simp [Band.cols,Band.r] at hc hd ⊢ <;> unfold ring gap <;> omega

theorem Band.owner (g : Band) {k a b c : Nat} (ha : a < k) (hb : b < k)
    (hc : c ∈ g.cols k a) (hd : c ∈ g.cols k b) : a = b := by
  cases g <;> simp [Band.cols] at hc hd <;> omega

theorem Band.neighbors (g : Band) {k a b c d : Nat} (hk : 6 ≤ k) (ha : a < k)
    (hb : b < k) (hc : c ∈ g.cols k a) (hd : d ∈ g.cols k b)
    (lo : 2 ≤ gap a b) (hi : gap a b + 2 ≤ k) : 2 ≤ ring (3*k+g.r) c d := by
  cases g <;> simp [Band.cols,Band.r] at hc hd ⊢ <;> unfold ring <;> unfold gap at * <;> omega

structure PairOK (t cut : Nat) (side : Nat → Nat → Bool) (i j c d : Nat) : Prop where
  next : j=i+1 → 2 ≤ ring t c d
  second : j=i+2 → c ≠ d
  owner : c=d → 2*i ≤ cut ∧ cut ≤ 2*j ∧ side i c ≠ side j d

theorem row_certificate {s t cut : Nat} {f : Nat → List Nat} {side : Nat → Nat → Bool}
    (width : 12 ≤ t)
    (valid : ∀ i, i<s → (f i).Nodup ∧ ∀ c ∈ f i, c<t)
    (apart : ∀ i, i<s → ∀ c ∈ f i, ∀ d ∈ f i, c≠d → t < 4*ring t c d)
    (pairs : ∀ i j, i<j → j<s → ∀ c ∈ f i, ∀ d ∈ f j, PairOK t cut side i j c d) :
    Mutual s t (board f s) := by
  have lower {i j c d : Nat} (lt : i < j) (hj : j < s) (hc : c ∈ f i) (hd : d ∈ f j) :
      3 ≤ dist t (i,c) (j,d) := by
    have ok := pairs i j lt hj c hc d hd
    have hr := ok.next
    have hs := ok.second
    have h1 := (valid i (by omega)).2 c hc
    have h2 := (valid j hj).2 d hd
    change 3 ≤ gap i j + ring t c d
    unfold gap
    by_cases h : j=i+1
    · have := hr h; omega
    · by_cases h' : j=i+2
      · have := hs h'
        unfold ring gap
        omega
      · omega
  apply sparse_mutual (cut:=cut)
  · constructor
    · rintro ⟨i,c⟩ hh ⟨j,d⟩ jj ne
      obtain ⟨hi,hc⟩ := mem_board.mp hh
      obtain ⟨hj,hd⟩ := mem_board.mp jj
      by_cases lt : i<j
      · exact lower lt hj hc hd
      · by_cases gt : j<i
        · rw [dist_comm]; exact lower gt hi hd hc
        · have eq : i=j := by omega
          subst j
          have neq : c≠d := fun e => ne (Prod.ext rfl e)
          have := apart i hi c hc d hd neq
          simp [dist,gap]; omega
    · intro i c d hc hd
      exact apart i (mem_board.mp hc).1 c (mem_board.mp hc).2 d (mem_board.mp hd).2
    · intro i j l c hij hjl h1 h2 h3
      obtain ⟨_,a⟩ := mem_board.mp h1
      obtain ⟨b,c'⟩ := mem_board.mp h2
      obtain ⟨d,e⟩ := mem_board.mp h3
      have p := ((pairs i j hij b c a c c').owner rfl).2.2
      have q := ((pairs j l hjl d c c' c e).owner rfl).2.2
      have r := ((pairs i l (by omega) d c a c e).owner rfl).2.2
      exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _ p q r
    · intro i j c lt hi hj
      obtain ⟨_,a⟩ := mem_board.mp hi
      obtain ⟨b,d⟩ := mem_board.mp hj
      have h := (pairs _ _ lt b _ a _ d).owner rfl
      exact ⟨h.1,h.2.1⟩
  · exact unique_board s (fun i hi => (valid i hi).1)
  · rintro ⟨i,c⟩ h
    obtain ⟨hi,hc⟩ := mem_board.mp h
    exact ⟨hi,(valid i hi).2 c hc⟩

end Cylinder.Layout

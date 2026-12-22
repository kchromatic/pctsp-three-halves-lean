module

public import PCTSP.Slack

@[expose] public section

/-! The sharp example for the additive loss, on six vertices and seven
labelled edges. The four joins are classified by their two non-tree
labels, using the same fundamental-cut completion as the recovery proof. -/
namespace PCTSP.Recovery.Sharp
open Finset Model

inductive Vertex
  | a | b | c | d | w | z
  deriving DecidableEq

inductive Label
  | aw | bw | cz | dz | ac | bd | wz
  deriving DecidableEq

open Vertex Label

instance : Fintype Vertex := ⟨{a,b,c,d,w,z}, by intro v; cases v <;> simp⟩
instance : Fintype Label := ⟨{aw,bw,cz,dz,ac,bd,wz}, by intro e; cases e <;> simp⟩

def graph : Graph Vertex Label where
  a
    | aw | ac => a
    | bw | bd => b
    | cz => c
    | dz => d
    | wz => w
  b
    | aw | bw => w
    | cz | dz | wz => z
    | ac => c
    | bd => d

def term : Finset Vertex := {a,b,c,d}
def region : Finset Vertex := {w,z}
def tolls : Finset (Finset Vertex) := {region}
def one : Finset Vertex → ℚ := fun _ => 1

def lengths (τ : ℚ) : Label → ℚ
  | ac | bd => 1
  | wz => τ
  | _ => 0

def J₀ : Finset Label := {aw,bw,cz,dz}
def J₁ : Finset Label := {ac,bw,dz,wz}
def J₁' : Finset Label := {bd,aw,cz,wz}
def J₂ : Finset Label := {ac,bd}

private def D : Finset Label := {aw,bw,cz,dz,wz}
private def fundamental : Label → Finset Vertex
  | aw => {a}
  | bw => {b}
  | cz => {c}
  | dz => {d}
  | wz => {a,b,w}
  | _ => ∅

private theorem tree : Fundamental graph D fundamental := by
  intro e
  cases e <;> decide

theorem is_join₀ : Join graph term J₀ := by
  apply Contraction.of_singletons
  intro v
  cases v <;> decide
theorem is_join₁ : Join graph term J₁ := by
  apply Contraction.of_singletons
  intro v
  cases v <;> decide
theorem is_join₁' : Join graph term J₁' := by
  apply Contraction.of_singletons
  intro v
  cases v <;> decide
theorem is_join₂ : Join graph term J₂ := by
  apply Contraction.of_singletons
  intro v
  cases v <;> decide

/-- An exact list, not just four feasible examples. -/
theorem classified (J : Finset Label) :
    Join graph term J ↔ J = J₀ ∨ J = J₁ ∨ J = J₁' ∨ J = J₂ := by
  constructor
  · intro hj
    have hsub : J ⊆ (J \ D) ∪ D := by
      intro e he
      by_cases h : e ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
    have hkeep : ((J \ D) ∪ D) \ D ⊆ J := by
      intro e he
      obtain ⟨he',hne⟩ := mem_sdiff.mp he
      exact (mem_sdiff.mp ((mem_union.mp he').resolve_right hne)).1
    have he := complete_eq tree hj hsub hkeep
    have hcases : J \ D = ∅ ∨ J \ D = {ac} ∨ J \ D = {bd} ∨ J \ D = {ac,bd} := by
      by_cases h : ac ∈ J <;> by_cases k : bd ∈ J
      · right; right; right; ext e; cases e <;> simp [D,h,k]
      · right; left; ext e; cases e <;> simp [D,h,k]
      · right; right; left; ext e; cases e <;> simp [D,h,k]
      · left; ext e; cases e <;> simp [D,h,k]
    rcases hcases with h | h | h | h <;> rw [h] at he <;> rw [← he] <;> decide
  · rintro (rfl|rfl|rfl|rfl)
    · exact is_join₀
    · exact is_join₁
    · exact is_join₁'
    · exact is_join₂

abbrev X := JoinSpace graph term
def j₀ : X := ⟨J₀,is_join₀⟩
def j₁ : X := ⟨J₁,is_join₁⟩
def j₁' : X := ⟨J₁',is_join₁'⟩
def j₂ : X := ⟨J₂,is_join₂⟩

private theorem all_cases (j : X) : j = j₀ ∨ j = j₁ ∨ j = j₁' ∨ j = j₂ := by
  rcases (classified j.val).mp j.property with h|h|h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

def discounted (τ : ℚ) (j : X) := score graph (lengths τ) tolls one j.val
def priced (τ : ℚ) (p : Finset Vertex → ℚ) (j : X) := affine graph term (lengths τ) tolls p j

private theorem amounts (τ : ℚ) (p : Finset Vertex → ℚ) (j : X) :
    discounted τ j = (∑ e ∈ j.val, lengths τ e) +
      max (((j.val ∩ graph.cut region).card : ℚ) - 2) 0 ∧
    priced τ p j = (∑ e ∈ j.val, lengths τ e) +
      p region * ((((j.val ∩ graph.cut region).card / 2 : ℕ) : ℚ) - 1) := by
  simp [discounted,score,tolls,one,mass_ind,priced,affine,length,cost_ind,Pricing.lin,passages]

theorem table (τ : ℚ) (p : Finset Vertex → ℚ) :
    (discounted τ j₀ = 2 ∧ priced τ p j₀ = p region) ∧
    (discounted τ j₁ = 1 + τ ∧ priced τ p j₁ = 1 + τ) ∧
    (discounted τ j₁' = 1 + τ ∧ priced τ p j₁' = 1 + τ) ∧
    (discounted τ j₂ = 2 ∧ priced τ p j₂ = 2 - p region) := by
  have h₀ : (j₀.val ∩ graph.cut region).card = 4 := by decide
  have h₁ : (j₁.val ∩ graph.cut region).card = 2 := by decide
  have h₁' : (j₁'.val ∩ graph.cut region).card = 2 := by decide
  have h₂ : (j₂.val ∩ graph.cut region).card = 0 := by decide
  rw [(amounts τ p j₀).1, (amounts τ p j₀).2, (amounts τ p j₁).1, (amounts τ p j₁).2,
    (amounts τ p j₁').1, (amounts τ p j₁').2, (amounts τ p j₂).1, (amounts τ p j₂).2,
    h₀,h₁,h₁',h₂]
  norm_num [j₀,j₁,j₁',j₂,J₀,J₁,J₁',J₂,lengths,sub_eq_add_neg,sum_insert]
  repeat' first | rw [sum_insert] | decide


/-- The single edge wz connects the entire toll region internally. -/
theorem connects :
    ∀ C ∈ tolls, ∀ S ⊂ C, S.Nonempty →
      ∃ e ∈ ({wz} : Finset Label) ∩ graph.cut S, graph.a e ∈ C ∧ graph.b e ∈ C := by
  intro C hc S hs hn
  have he : C = region := mem_singleton.mp hc
  subst C
  refine ⟨wz,mem_inter.mpr ⟨mem_singleton_self _,?_⟩,by decide,by decide⟩
  apply Contraction.mem_cut.mpr
  by_cases hw : w ∈ S
  · exact Or.inl ⟨hw,fun hz => hs.2 (insert_subset hw (singleton_subset_iff.mpr hz))⟩
  · obtain ⟨v,hv⟩ := hn
    have h : v = w ∨ v = z := by simpa [region] using hs.1 hv
    have hz : v = z := h.resolve_left (fun h => hw (h ▸ hv))
    exact Or.inr ⟨(show z ∈ S from hz ▸ hv),hw⟩

/-- The gap is exactly the cost of the edge making the interior connected. -/
theorem sharp (τ : ℚ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Best graph term (lengths τ) tolls one J₁ ∧
    discounted τ j₁ = 1 + τ ∧
    PriceValue graph term (lengths τ) tolls one univ 1 ∧
    discounted τ j₁ - 1 = ∑ e ∈ ({wz} : Finset Label), lengths τ e := by
  obtain ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a1',b1'⟩,⟨a2,b2⟩⟩ := table τ one
  refine ⟨⟨is_join₁,?_⟩,a1,⟨⟨one,?_,?_⟩,?_⟩,?_⟩
  · intro K hk
    let j : X := ⟨K,hk⟩
    change discounted τ j₁ ≤ discounted τ j
    rcases all_cases j with h|h|h|h <;> rw [h] <;> linarith
  · exact fun _ _ => by norm_num [one]
  · intro j _
    change 1 ≤ priced τ one j
    rcases all_cases j with h|h|h|h <;> rw [h] <;> simp only [one] at * <;> linarith
  · intro η p hp
    have h0' : η ≤ priced τ p j₀ := hp.2 j₀ (subset_univ _)
    have h2' : η ≤ priced τ p j₂ := hp.2 j₂ (subset_univ _)
    obtain ⟨⟨_,e0⟩,_,_,⟨_,e2⟩⟩ := table τ p
    linarith only [h0',h2',e0,e2]
  · rw [a1,sum_singleton]
    simp [lengths]

/-- At the optimal price one, *every* join is cheapest for the affine
objective. Only two of them minimize the discounted objective. -/
theorem recovery_issue (j : X) :
    priced 0 one j = 1 ∧
    (Best graph term (lengths 0) tolls one j.val ↔ j = j₁ ∨ j = j₁') := by
  have h := (sharp 0 le_rfl (by norm_num)).1
  obtain ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a1',b1'⟩,⟨a2,b2⟩⟩ := table 0 one
  constructor
  · rcases all_cases j with h|h|h|h <;> rw [h] <;> norm_num [b0,b1,b1',b2,one]
  constructor
  · intro hj
    have hle : discounted 0 j ≤ discounted 0 j₁ := hj.2 _ is_join₁
    rcases all_cases j with he|he|he|he
    · rw [he,a0,a1] at hle; norm_num at hle
    · exact Or.inl he
    · exact Or.inr he
    · rw [he,a2,a1] at hle; norm_num at hle
  · rintro (rfl | rfl)
    · exact h
    · refine ⟨is_join₁',?_⟩
      intro K hk
      have he : discounted 0 j₁' = discounted 0 j₁ := a1'.trans a1.symm
      exact he.trans_le (h.2 _ hk)

end PCTSP.Recovery.Sharp


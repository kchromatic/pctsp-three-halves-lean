module

public import Uniform.Frontier.TCutCore

@[expose] public section


/-!
# An integer augmenting-path procedure on undirected labelled multigraphs

The flow on a label is a signed integer. An orientation is enabled when
a whole packet of size d can be sent in that direction. We compute
the reachable set by simultaneous expansion and recover a path using
only finite scans. At most |V| expansions suffice for reachability.
Backtracking may recompute earlier layers. It never needs a search
through walks or a choice of witnesses outside the algorithm.
-/

namespace WTAP.Time.TCut.Flow
open Finset WTAP.Local.Separation

variable {V K : Type} [DecidableEq V] (G : Graph V K)
    (w : K → ℕ) (u : K → ℤ) (d : ℕ)

/-- Explicit list of both orientations of every input edge. -/
def arcs (keys : List K) := keys.flatMap fun k => [(k,false),(k,true)]

theorem arcs_length (keys : List K) : (arcs keys).length = 2 * keys.length := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp [arcs] at ih ⊢
    omega

theorem arcs_full (keys : List K) (hk : ∀ k, k ∈ keys) (a : K × Bool) :
    a ∈ arcs keys := by
  rcases a with ⟨k,b⟩
  cases b <;> simp [arcs,hk]

/-- At the false end of a label, sending a packet increases its flow.
At the true end, sending a packet decreases its flow. -/
def can (a : K × Bool) : Prop :=
  if a.2 then -(w a.1 : ℤ) + d ≤ u a.1 else u a.1 + d ≤ w a.1

instance (a : K × Bool) : Decidable (can w u d a) := by
  unfold can
  split <;> infer_instance

def enters (A : Finset V) (x : V) (a : K × Bool) : Bool :=
  decide (G.ends a.1 a.2 ∈ A ∧ G.ends a.1 (!a.2) = x ∧ can w u d a)

variable (keys : List K) (s : V)

def pred? (A : Finset V) (x : V) :=
  (arcs keys).find? (enters G w u d A x)

variable [Fintype V]

def expand (A : Finset V) : Finset V :=
  univ.filter fun x => x ∈ A ∨ (pred? G w u d keys A x).isSome

def reach : ℕ → Finset V
  | 0 => {s}
  | n+1 => expand G w u d keys (reach n)

theorem monotone (n : ℕ) :
    reach G w u d keys s n ⊆ reach G w u d keys s (n+1) :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,Or.inl h⟩

theorem source (n : ℕ) : s ∈ reach G w u d keys s n := by
  induction n with
  | zero => simp [reach]
  | succ n ih => exact monotone G w u d keys s n ih

theorem progress (n : ℕ) :
    reach G w u d keys s n = reach G w u d keys s (n+1) ∨
    n+1 ≤ (reach G w u d keys s n).card := by
  induction n with
  | zero => right; simp [reach]
  | succ n ih =>
    rcases ih with he|hc
    · exact .inl (congrArg (expand G w u d keys) he)
    by_cases h : reach G w u d keys s n = reach G w u d keys s (n+1)
    · exact .inl (congrArg (expand G w u d keys) h)
    have hlt := card_lt_card (ssubset_of_subset_of_ne (monotone G w u d keys s n) h)
    right
    omega

def shore := reach G w u d keys s (Fintype.card V)

theorem stable : shore G w u d keys s = expand G w u d keys (shore G w u d keys s) := by
  rcases progress G w u d keys s (Fintype.card V) with he|hc
  · exact he
  · have := card_le_univ (reach G w u d keys s (Fintype.card V))
    omega

theorem closed (hk : ∀ k, k ∈ keys) (a : K × Bool)
    (h : G.ends a.1 a.2 ∈ shore G w u d keys s)
    (ha : can w u d a) :
    G.ends a.1 (!a.2) ∈ shore G w u d keys s := by
  rw [stable]
  refine mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩
  cases hp : pred? G w u d keys (shore G w u d keys s) (G.ends a.1 (!a.2)) with
  | some _ => rfl
  | none =>
    have hn := List.find?_eq_none.mp hp a (arcs_full keys hk a)
    exact (hn (decide_eq_true ⟨h,rfl,ha⟩)).elim

/-- Only one recursive call per layer, irrespective of how many paths
could lead to the target. -/
def route : ℕ → V → List (K × Bool)
  | 0, _ => []
  | n+1, x =>
    let A := reach G w u d keys s n
    if x ∈ A then route n x
    else match pred? G w u d keys A x with
      | none => []
      | some a => a :: route n (G.ends a.1 a.2)

theorem route_length (n : ℕ) (x : V) : (route G w u d keys s n x).length ≤ n := by
  induction n generalizing x with
  | zero => simp [route]
  | succ n ih =>
    rw [route]
    dsimp only
    split
    · exact (ih x).trans (Nat.le_succ n)
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

/-- Indicator of membership in an arbitrary cut. -/
def bit (X : Finset V) (x : V) : ℤ := if x ∈ X then 1 else 0

def diff (X : Finset V) (k : K) :=
  bit X (G.ends k false) - bit X (G.ends k true)

def cap (w : K → ℕ) (u : K → ℤ) : Prop := ∀ k, -(w k : ℤ) ≤ u k ∧ u k ≤ w k

def signed (d : ℕ) (j : Bool) : ℤ := if j then -(d:ℤ) else d

variable [DecidableEq K]

/-- Packet contribution on one label. -/
def delta : List (K × Bool) → K → ℤ
  | [], _ => 0
  | a :: P, k => if k = a.1 then signed d a.2 else delta P k

variable [Fintype K]

/-- The nonzero entries of a partial packet have both endpoints already
reached. This invariant rules out using the next label twice. -/
structure Packet (A : Finset V) (x : V) (P : List (K × Bool)) : Prop where
  inside : ∀ k, delta d P k ≠ 0 → ∀ j, G.ends k j ∈ A
  fits : cap w (fun k => u k + delta d P k)
  balance : ∀ X, ∑ k, diff G X k * delta d P k = (bit X s - bit X x) * d

omit [Fintype V] in
theorem packet_empty (h : cap w u) (A : Finset V) :
    Packet G w u d s A s [] := by
  constructor
  · simp [delta]
  · simpa [delta] using h
  · simp [delta]

omit [Fintype V] in
theorem packet_step {A B : Finset V} (hab : A ⊆ B)
    {P : List (K × Bool)} (a : K × Bool) (x : V)
    (hp : Packet G w u d s A (G.ends a.1 a.2) P)
    (hs : G.ends a.1 a.2 ∈ A) (ht : G.ends a.1 (!a.2) = x)
    (hx : x ∈ B) (hnew : x ∉ A) (ha : can w u d a) :
    Packet G w u d s B x (a :: P) := by
  have hz : delta d P a.1 = 0 := by
    by_contra hn
    exact hnew (ht ▸ hp.inside a.1 hn (!a.2))
  constructor
  · intro k h j
    by_cases he : k = a.1
    · subst k
      rcases Bool.eq_or_eq_not j a.2 with hj|hj
      · rw [hj]; exact hab hs
      · rw [hj,ht]; exact hx
    · exact hab (hp.inside k (by simpa [delta,he] using h) j)
  · intro k
    by_cases he : k = a.1
    · subst k
      have hh := hp.fits a.1
      unfold can at ha
      cases hj : a.2 <;> simp [delta,signed,hj,hz] at ha hh ⊢ <;> omega
    · simpa only [delta,ite_eq_right he] using hp.fits k
  · intro X
    have row (k : K) :
        diff G X k * delta d (a :: P) k =
        diff G X k * delta d P k +
          if k = a.1 then diff G X k * signed d a.2 else 0 := by
      by_cases he : k = a.1
      · simp [he,delta,hz]
      · simp [he,delta]
    simp_rw [row]
    rw [sum_add_distrib, sum_ite_eq',ite_eq_left (mem_univ _),hp.balance,← ht]
    cases hj : a.2 <;> simp [diff,signed] <;> ring


theorem route_spec (h : cap w u) (n : ℕ) {x : V} (hx : x ∈ reach G w u d keys s n) :
    Packet G w u d s (reach G w u d keys s n) x (route G w u d keys s n x) := by
  induction n generalizing x with
  | zero =>
    have : x = s := mem_singleton.mp hx
    subst x
    exact packet_empty G w u d s h _
  | succ n ih =>
    rw [route]
    by_cases hmem : x ∈ reach G w u d keys s n
    · rw [ite_eq_left hmem]
      have h₀ := ih hmem
      exact ⟨fun k hk j => monotone G w u d keys s n (h₀.inside k hk j),
        h₀.fits,h₀.balance⟩
    · rw [ite_eq_right hmem]
      cases he : pred? G w u d keys (reach G w u d keys s n) x with
      | none =>
        have hp := ((mem_filter.mp hx).2.resolve_left hmem)
        simp [he] at hp
      | some a =>
        have h₁ : enters G w u d (reach G w u d keys s n) x a = true :=
          List.find?_some he
        obtain ⟨hs,ht,ha⟩ := of_decide_eq_true h₁
        exact packet_step G w u d s (monotone G w u d keys s n) a x
          (ih hs) hs ht hx hmem ha

end WTAP.Time.TCut.Flow



/-!
# Capacity scaling with 2m searches per binary digit

Use a packet history, rather than a function that recomputes earlier
flows whenever it is called. A read of one flow coordinate scans this
history. Each packet has at most |V| labels and each scale contributes
at most 2m packets. All capacities are nonnegative integers.
-/

namespace WTAP.Time.TCut.Flow
open Finset WTAP.Local.Separation

variable {V K : Type} [LinearOrder V] [DecidableEq K]
    (G : Graph V K) (w : K → ℕ) (s t : V)

abbrev Trace (K : Type) := List (ℕ × List (K × Bool))

def read : Trace K → K → ℤ
  | [], _ => 0
  | (d,P) :: F, k => read F k + delta d P k

def total : Trace K → ℕ
  | [] => 0
  | (d,_) :: F => total F + d

variable [Fintype V] [Fintype K]

/-- Every stored packet has polynomial size. The boundary of the flow
on any vertex set is the flow value times the boundary of the s,t pair. -/
structure Good (b : ℕ) (F : Trace K) : Prop where
  fits : cap w (read F)
  balance : ∀ X, ∑ k, diff G X k * read F k = (bit X s - bit X t) * (total F : ℤ)
  size : ∀ a ∈ F, a.1 ≤ 2^b ∧ a.2.length ≤ Fintype.card V

def Level (F : Trace K) (d : ℕ) : Prop :=
  ∃ X, s ∈ X ∧ t ∉ X ∧ value G w X ≤ total F + d * Fintype.card K

variable {b d : ℕ} {F : Trace K}

theorem init_good (b : ℕ) : Good G w s t b [] := by
  constructor
  · intro k
    simp [read]
  · simp [read,total]
  · simp

theorem weak_dual (h : Good G w s t b F) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    total F ≤ value G w X := by
  have hh : ∑ k, diff G X k * read F k ≤ (value G w X : ℤ) := by
    unfold value
    rw [Nat.cast_sum]
    refine sum_le_sum (fun k _ => ?_)
    have hk := h.fits k
    by_cases h₁ : G.ends k false ∈ X <;> by_cases h₂ : G.ends k true ∈ X <;>
      simp [edge,diff,bit,h₁,h₂] <;> omega
  rw [h.balance] at hh
  simpa [bit,hs,ht] using hh

omit [Fintype V] [DecidableEq K] in
theorem value_bound {W : ℕ} (hw : ∀ k, w k ≤ W) (X : Finset V) :
    value G w X ≤ W * Fintype.card K := by
  calc
    _ ≤ ∑ _ : K, W := by
      exact sum_le_sum fun k _ => by unfold edge; split <;> simp [hw]
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] [DecidableEq K] in
theorem level_mono {F' : Trace K} (h : Level G w s t F d) (hF : total F ≤ total F')
    {r : ℕ} (hr : d ≤ r) : Level G w s t F' r := by
  obtain ⟨X,hs,ht,hx⟩ := h
  exact ⟨X,hs,ht,hx.trans (Nat.add_le_add hF (Nat.mul_le_mul_right _ hr))⟩

variable (keys : List K)

theorem low_shore (hk : ∀ k, k ∈ keys) (h : Good G w s t b F)
    (ht : t ∉ shore G w (read F) d keys s) :
    value G w (shore G w (read F) d keys s) ≤ total F + (d-1) * Fintype.card K := by
  let X := shore G w (read F) d keys s
  have boundary (k : K) :
      (edge (G.ends k false) (G.ends k true) (w k) X : ℤ) ≤
      diff G X k * read F k + ((d-1 : ℕ) : ℤ) := by
    by_cases ha : G.ends k false ∈ X
    · by_cases hb : G.ends k true ∈ X
      · simp [edge,diff,bit,ha,hb]
      · have hn : ¬ can w (read F) d (k,false) :=
          fun hc => hb (closed G w (read F) d keys s hk (k,false) ha hc)
        simp [edge,diff,bit,ha,hb,can] at hn ⊢
        omega
    · by_cases hb : G.ends k true ∈ X
      · have hn : ¬ can w (read F) d (k,true) :=
          fun hc => ha (closed G w (read F) d keys s hk (k,true) hb hc)
        simp [edge,diff,bit,ha,hb,can] at hn ⊢
        omega
      · simp [edge,diff,bit,ha,hb]
  have hh := sum_le_sum (s := (univ : Finset K)) (fun k _ => boundary k)
  have hs : s ∈ X := source G w (read F) d keys s _
  change t ∉ X at ht
  rw [← Nat.cast_sum,sum_add_distrib,h.balance,sum_const,card_univ,nsmul_eq_mul] at hh
  change (value G w X : ℤ) ≤ _ at hh
  simp [bit,hs,ht] at hh
  change value G w X ≤ _
  rw [Nat.mul_comm]
  exact_mod_cast hh

theorem push_good (h : Good G w s t b F) (hd : d ≤ 2^b)
    (ht : t ∈ shore G w (read F) d keys s) :
    Good G w s t b ((d,route G w (read F) d keys s (Fintype.card V) t)::F) := by
  have hp := route_spec G w (read F) d keys s h.fits (Fintype.card V) ht
  constructor
  · exact hp.fits
  · intro X
    simp only [read,mul_add,sum_add_distrib,h.balance,hp.balance,total,Nat.cast_add]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨hd,route_length G w _ _ keys s _ _⟩
    · exact h.size a ha

def step (d : ℕ) (F : Trace K) : Trace K :=
  let u := read F
  if t ∈ shore G w u d keys s then
    (d,route G w u d keys s (Fintype.card V) t)::F
  else F

theorem step_spec (hk : ∀ k, k ∈ keys) (h : Good G w s t b F) (hd : d ≤ 2^b) :
    let Q := step G w s t keys d F
    Good G w s t b Q ∧ Q.length ≤ F.length + 1 ∧ total F ≤ total Q ∧
      (Level G w s t Q (d-1) ∨ total Q = total F + d) := by
  intro Q
  unfold Q step
  dsimp only
  split
  · rename_i ht
    exact ⟨push_good G w s t keys h hd ht,le_rfl,Nat.le_add_right _ _,Or.inr rfl⟩
  · rename_i ht
    exact ⟨h,Nat.le_succ _,le_rfl,Or.inl ⟨_,source G w (read F) d keys s _,ht,
      low_shore G w s t keys hk h ht⟩⟩

def repeatStep (d : ℕ) (F : Trace K) : ℕ → Trace K
  | 0 => F
  | i+1 => step G w s t keys d (repeatStep d F i)

theorem repeat_spec (hk : ∀ k, k ∈ keys) (h : Good G w s t b F) (hd : d ≤ 2^b)
    (i : ℕ) :
    let Q := repeatStep G w s t keys d F i
    Good G w s t b Q ∧ Q.length ≤ F.length + i ∧
      (Level G w s t Q (d-1) ∨ total Q = total F + i * d) := by
  induction i with
  | zero => exact ⟨h,le_rfl,Or.inr (by simp [repeatStep])⟩
  | succ i ih =>
    obtain ⟨hg,hl,hor⟩ := ih
    obtain ⟨hg',hl',hm,hstep⟩ := step_spec G w s t keys hk hg hd
    refine ⟨hg',hl'.trans (Nat.succ_le_succ hl),?_⟩
    rcases hor with ha | he
    · exact Or.inl (level_mono G w s t ha hm le_rfl)
    rcases hstep with ha | he'
    · exact Or.inl ha
    · exact Or.inr (he'.trans (by rw [he,Nat.succ_mul,add_assoc]))


/-- The gap to a witnessing cut is at most twice the packet size times
m at entry. Unless the search gets stuck, 2m packets close that gap. -/
def phase (d : ℕ) (F : Trace K) : Trace K :=
  repeatStep G w s t keys d F (2 * Fintype.card K)

theorem phase_spec (hk : ∀ k, k ∈ keys) (h : Good G w s t b F) (hd : d ≤ 2^b)
    (hl : Level G w s t F (2*d)) :
    let Q := phase G w s t keys d F
    Good G w s t b Q ∧ Q.length ≤ F.length + 2 * Fintype.card K ∧
      Level G w s t Q (d-1) := by
  intro Q
  obtain ⟨hg,hs,hh⟩ := repeat_spec G w s t keys hk h hd (2*Fintype.card K)
  refine ⟨hg,hs,?_⟩
  rcases hh with hh|hh
  · exact hh
  obtain ⟨X,hx,ht,hb⟩ := hl
  refine ⟨X,hx,ht,hb.trans ?_⟩
  change total Q = _ at hh
  rw [hh,mul_right_comm 2 d]
  exact Nat.le_add_right _ _

/-- Descend from packet size 2^r to packet size 1. -/
def scale : ℕ → Trace K → Trace K
  | 0, F => phase G w s t keys 1 F
  | r+1, F => scale r (phase G w s t keys (2^(r+1)) F)

theorem scale_spec (hk : ∀ k, k ∈ keys) (h : Good G w s t b F)
    (r : ℕ) (hr : r ≤ b) (hl : Level G w s t F (2*2^r)) :
    let Q := scale G w s t keys r F
    Good G w s t b Q ∧ Q.length ≤ F.length + (r+1)*(2 * Fintype.card K) ∧
      Level G w s t Q 0 := by
  induction r generalizing F with
  | zero =>
    have hh := phase_spec G w s t keys hk h (d:=1) (Nat.one_le_pow _ _ (by decide)) hl
    simpa [scale] using hh
  | succ r ih =>
    have hd := Nat.pow_le_pow_right (n:=2) (by decide) hr
    obtain ⟨hg,hs,hh⟩ := phase_spec G w s t keys hk h hd hl
    have hh' := level_mono G w s t hh (F' := phase G w s t keys (2^(r+1)) F)
      le_rfl (r:=2*2^r) (by rw [pow_succ',Nat.sub_le_iff_le_add]; omega)
    obtain ⟨hq,hq',hf⟩ := ih hg (Nat.le_of_succ_le hr) hh'
    refine ⟨hq,hq'.trans ?_,hf⟩
    rw [Nat.succ_mul (r+1)]
    omega

def result (b : ℕ) : Trace K := scale G w s t keys b []

theorem result_spec (hk : ∀ k, k ∈ keys) (hst : s ≠ t)
    (hw : ∀ k, w k ≤ 2^b) :
    let F := result G w s t keys b
    Good G w s t b F ∧ F.length ≤ (b+1)*(2 * Fintype.card K) ∧ Level G w s t F 0 := by
  have hh : Level G w s t [] (2*2^b) := by
    refine ⟨{s},by simp,by simp [hst.symm],?_⟩
    have hw' : ∀ k, w k ≤ 2*2^b := fun k => (hw k).trans (by omega)
    simpa only [total,Nat.zero_add] using value_bound G w hw' {s}
  simpa only [result,List.length_nil,Nat.zero_add] using
    scale_spec G w s t keys hk (init_good G w s t b) b le_rfl hh

/-- A final residual search at unit scale returns a minimum s-t shore. -/
def cut (G : Graph V K) (w : K → ℕ) (keys : List K) (b : ℕ) (s t : V) : Finset V :=
  shore G w (read (result G w s t keys b)) 1 keys s

theorem cut_correct (hk : ∀ k, k ∈ keys) (hw : ∀ k, w k ≤ 2^b) :
    Correct (G.intCapacity w) (cut G w keys b) := by
  rw [← value_eq]
  intro s t hst
  let F := result G w s t keys b
  obtain ⟨hg,_,X,hx,ht,hv⟩ := result_spec G w s t keys hk hst hw
  change value G w X ≤ total F + _ at hv
  simp at hv
  have hno : t ∉ shore G w (read F) 1 keys s := by
    intro hyes
    have h' := push_good G w s t keys hg (d:=1) (Nat.one_le_pow _ _ (by decide)) hyes
    have hbig := weak_dual G w s t h' hx ht
    change total F + 1 ≤ value G w X at hbig
    omega
  have hsmall := low_shore G w s t keys hk hg hno
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at hsmall
  exact ⟨source G w (read F) 1 keys s _,hno,fun _ ha hb =>
    hsmall.trans (weak_dual G w s t hg ha hb)⟩

end WTAP.Time.TCut.Flow

#print axioms WTAP.Time.TCut.Flow.cut_correct

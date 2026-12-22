module

public import PCTSP.RuntimeWalkNativeV8
public import PCTSP.RuntimeRayBridgeV8
public import PCTSP.RuntimeActiveDataV8
public import PCTSP.ActiveJoinInputV8

@[expose] public section

/-! Guard size and refinement of the bounded-growth raw active walk.
The ray semantics is factored as a local fidelity contract. -/
namespace PCTSP.RuntimeWalkSpec
set_option maxHeartbeats 800000
open Finset Turing.MultiTapeTM
open PCTSP.RuntimeWalk PCTSP.RuntimeActiveData
open PCTSP.Model ActiveJoin
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {T : Finset V}

def packPoint (k : E ≃ Fin m) (x : ActiveJoin.Point E) : RuntimeOddCut.Point :=
  (x.1,List.ofFn fun i => x.2 (k.symm i))

def packState (T : Finset V) (v : V ≃ Fin n) (k : E ≃ Fin m)
    (x : ActiveJoin.Point E) (rs : List (ActiveJoin.Row T E)) : State :=
  (packPoint k x,rs.map (encodeRow T v k))

def pointBits (m f : ℕ) := 2*(f+2)+1+m*(2*(f+2)+1)

def sizeBudget (m n f : ℕ) :=
  2*pointBits m f+1+(2*(2*m+3*n+20)+20)

theorem int_bits {z : ℤ} {f : ℕ} (h : z.natAbs ≤ 2^f) :
    (encIntBin z).length ≤ f+2 := by
  rw [length_encIntBin]
  have h' := Nat.size_le_size h
  rw [Nat.size_pow] at h'
  omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem point_bits (k : E ≃ Fin m) (x : ActiveJoin.Point E) {f : ℕ}
    (h : x.1.natAbs ≤ 2^f) (hg : ∀ e, (x.2 e).natAbs ≤ 2^f) :
    (RuntimeOddCut.pointEnc (packPoint k x)).length ≤ pointBits m f := by
  have hh := length_encList_le encIntBin (List.ofFn (fun i => x.2 (k.symm i))) (b := f+2)
    (by intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact int_bits (hg (k.symm i)))
  rw [List.length_ofFn] at hh
  rw [packPoint,RuntimeOddCut.pointEnc,length_encProd]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (int_bits h))) hh

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem row_fields (v : V ≃ Fin n) (k : E ≃ Fin m) (r : ActiveJoin.Row T E) :
    (encodeRow T v k r).2.1 ≤ m ∧ (encodeRow T v k r).2.2.length ≤ n := by
  cases r <;> simp [encodeRow,WTAP.Frontier.Flow.mask]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem row_bits (v : V ≃ Fin n) (k : E ≃ Fin m) (r : ActiveJoin.Row T E) :
    (RuntimeOddCut.rowEnc (encodeRow T v k r)).length ≤ 2*(2*m+3*n+20)+20 := by
  let row := encodeRow T v k r
  have h := row_fields (T := T) v k r
  change row.2.1 ≤ m ∧ row.2.2.length ≤ n at h
  have hh := length_encList_le encBool row.2.2 (b := 1)
    (by intro a ha; cases a <;> rfl)
  have he : (encBool row.1.1).length = 1 ∧ (encBool row.1.2).length = 1 := by
    constructor <;> cases row.1.1 <;> cases row.1.2 <;> rfl
  change (RuntimeOddCut.rowEnc row).length ≤ _
  simp only [RuntimeOddCut.rowEnc,WTAP.Frontier.Flow.maskEnc,length_encProd,he.1,he.2,encUnary_apply,List.length_replicate]
  omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem move_bits (v : V ≃ Fin n) (k : E ≃ Fin m) (r : ActiveJoin.Row T E)
    (x : ActiveJoin.Point E) {f : ℕ} (h : x.1.natAbs ≤ 2^f)
    (hg : ∀ e, (x.2 e).natAbs ≤ 2^f) :
    (moveEnc (packPoint k x,encodeRow T v k r)).length ≤ sizeBudget m n f := by
  have hp := point_bits k x h hg
  have hr := row_bits v k r
  unfold moveEnc
  rw [length_encProd]
  change 2*(RuntimeOddCut.pointEnc (packPoint k x)).length+1+
    (RuntimeOddCut.rowEnc (encodeRow T v k r)).length ≤ _
  unfold sizeBudget
  omega

/-- The local fidelity of the encoded ray to the typed ray. -/
def Faithful (g : Graph V E) (T : Finset V)
    (v : V ≃ Fin n) (k : E ≃ Fin m)
    (step : Step) (p : Params)
    (sep : ActiveJoin.Point E → Option (ActiveJoin.Row T E))
    (kernel : List (ActiveJoin.Row T E) → E → ℤ)
    (c : E → ℚ) (M f : ℕ) : Prop :=
  ∀ x rs a, Valid g T x → 0 < x.1 → high M x ≤ 2^f →
    Direction g M rs (ActiveJoin.orient c (kernel rs)) →
    ActiveJoin.shoot g sep M f x (ActiveJoin.orient c (kernel rs)) = some a →
    step p (packState T v k x rs) = some (packPoint k a.y,encodeRow T v k a.row)

omit [Fintype E] [DecidableEq E] in
theorem scale_width {M k f : ℕ} {x : ActiveJoin.Point E}
    (hm : 0 < M) (hd : 0 < x.1)
    (hf : M^(k+2)*x.1.toNat+1 ≤ 2^f) : x.1.natAbs ≤ 2^f := by
  have h1 : 0 < M^(k+2) := Nat.pow_pos hm
  have hb : x.1.toNat ≤ M^(k+2)*x.1.toNat := Nat.le_mul_of_pos_left _ h1
  have h' := hb.trans (Nat.le_of_succ_le hf)
  omega

/- Every guard is inactive on valid input and the actual raw iterate
coincides with the computed mathematical walk. -/
omit [Fintype V] [DecidableEq E] in
theorem iterate_matches {step : Step} {p : Params} {sep : ActiveJoin.Point E → Option (ActiveJoin.Row T E)}
    {kernel : List (ActiveJoin.Row T E) → E → ℤ} {c : E → ℚ} {M f j : ℕ}
    (v : V ≃ Fin n) (k : E ≃ Fin m)
    (hfaith : Faithful g T v k step p sep kernel c M f)
    (hs : Sep g T sep) (hM : 0 < M) (hk : Kernel g T M kernel)
    {rs : List (ActiveJoin.Row T E)} {x : ActiveJoin.Point E}
    (hx : Valid g T x) (hd : 0 < x.1) (ht : ∀ r ∈ rs, ActiveJoin.eval g x r = 0)
    (hfree : free g rs ≤ j) (hlen : rs.length+j ≤ Fintype.card E)
    (hf : M^(j+2)*x.1.toNat+1 ≤ 2^f) :
    ∃ a, ActiveJoin.walk g sep kernel c M f j rs x = some a ∧
      ((advance step (p,sizeBudget m n f))^[j] (packState T v k x rs)) =
        packState T v k a.point a.rows := by
  induction j generalizing x rs with
  | zero => exact ⟨⟨x,rs,[x],0⟩,rfl,rfl⟩
  | succ j ih =>
    let d := ActiveJoin.orient c (kernel rs)
    have hv : Direction g M rs d := orient_direction c (hk rs (by omega))
    have hh : high M x ≤ 2^f := by
      unfold high
      refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hM (by omega : 2 ≤ j+1+2)))) hf
    obtain ⟨a,ha,ha'⟩ := shoot_spec hs hx hd hv (orient_cost c _) hh
    have hraw := hfaith x rs a hx hd hh hv ha
    have hnext := next_bound ha'.cap hd.le hf
    have hb : a.y.1.natAbs ≤ 2^f := scale_width hM ha'.pos hnext
    have hcoords (e : E) : (a.y.2 e).natAbs ≤ 2^f := by
      have hh := valid_box ha'.valid e
      omega
    have hguard := move_bits v k a.row a.y hb hcoords
    have hstep : advance step (p,sizeBudget m n f) (packState T v k x rs) =
        packState T v k a.y (a.row::rs) := by
      unfold advance
      rw [hraw]
      change push (sizeBudget m n f) (packPoint k a.y,encodeRow T v k a.row)
        (packState T v k x rs) = _
      rw [push_spec _ _ _ hguard]
      rfl
    have hnew : ∀ r ∈ a.row::rs, ActiveJoin.eval g a.y r = 0 := by
      intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r
        exact ha'.tight
      · exact ha'.keep r h (ht r h)
    have hdrop := free_drop hv.vanish ha'.independent
    obtain ⟨b,hb,hb'⟩ := ih ha'.valid ha'.pos hnew (by omega) (by simp; omega) hnext
    let out : Walk T E := ⟨b.point,b.rows,x::b.visits,a.calls+b.calls⟩
    refine ⟨out,?_,?_⟩
    · simp [ActiveJoin.walk,ha,hb,out,d]
    · rw [Function.iterate_succ_apply,hstep,hb']

section Native
open WTAP.Frontier.Flow

def params (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m) (c : E → ℚ) (M f : ℕ) : Params :=
  ((RuntimeActiveData.net g T ht v k,mask v T),(clearCosts (costList k c),(M,f)))

theorem native_faithful (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m) (c : E → ℚ) (M f : ℕ) :
    Faithful g T v k nativeStep (params g T ht v k c M f)
      (RuntimeOddCut.sep g T ht v k) (RuntimeKernel.typedKernel g k.symm) c M f := by
  intro x rs a hx hd hf hv ha
  unfold nativeStep params packState
  rw [tangent_spec,orient_spec]
  have he := RuntimeRay.shoot_spec g T ht v k M f x
    (ActiveJoin.orient c (RuntimeKernel.typedKernel g k.symm rs))
  rw [ha] at he
  exact he

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem budget_eq (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m) (c : E → ℚ) (M f : ℕ) :
    budget (params g T ht v k c M f) = sizeBudget m n f := by
  simp [budget,params,RuntimeWalk.pointBits,sizeBudget,pointBits,encode]

/-- End-to-end native active walk from a supplied homogeneous feasible
start. Both concrete primitives are now instantiated. -/
theorem native_matches (g : Graph V E) (T : Finset V) (ht : Even T.card)
    (v : V ≃ Fin n) (k : E ≃ Fin m) (K : WTAP.Frontier.Active.KernelBound)
    (c : E → ℚ) (f : ℕ) (x : ActiveJoin.Point E)
    (hx : Valid g T x) (hd : 0 < x.1)
    (hf : (RuntimeKernel.lossBound K m)^(m+2)*x.1.toNat+1 ≤ 2^f) :
    ∃ a, ActiveJoin.walk g (RuntimeOddCut.sep g T ht v k) (RuntimeKernel.typedKernel g k.symm)
      c (RuntimeKernel.lossBound K m) f m [] x = some a ∧
      nativeWalk (params g T ht v k c (RuntimeKernel.lossBound K m) f,packPoint k x) =
        packState T v k a.point a.rows := by
  have hm : Fintype.card E = m := by simpa using Fintype.card_congr k
  obtain ⟨a,ha,ha'⟩ := iterate_matches (g := g) (T := T) v k
    (native_faithful g T ht v k c (RuntimeKernel.lossBound K m) f)
    (RuntimeOddCut.sep_spec g T ht v k) (RuntimeKernel.lossBound_pos K m)
    (RuntimeKernel.typed_kernel_spec K k.symm) hx hd (rs := [])
    (by simp) ((free_bound g []).trans_eq hm) (by simp [hm]) hf
  refine ⟨a,ha,?_⟩
  unfold nativeWalk RuntimeWalk.walk
  rw [budget_eq]
  have hlen : (params g T ht v k c (RuntimeKernel.lossBound K m) f).1.1.2.length = m := by
    simp [params,encode]
  simpa only [Prod.fst,Prod.snd,hlen,packState,List.map_nil] using ha'

end Native

end PCTSP.RuntimeWalkSpec

#print axioms PCTSP.RuntimeWalkSpec.iterate_matches

#print axioms PCTSP.RuntimeWalkSpec.native_matches

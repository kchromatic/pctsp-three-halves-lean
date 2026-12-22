module

public import PCTSP.RuntimeRayV8
public import PCTSP.RuntimeActiveDataV8

@[expose] public section

namespace PCTSP.RuntimeRay
open Finset WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open PCTSP.RuntimeOddCut
open PCTSP.RuntimeActiveData (encodeRow)
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : PCTSP.Graph V E) (T : Finset V) (ht : Even T.card)
  (v : V ≃ Fin n) (k : E ≃ Fin m)

def pointPack (x : ActiveJoin.Point E) : Point := (x.1,List.ofFn (x.2 ∘ k.symm))

def rayPack (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) : Input :=
  ((pack g T ht v k x).1,(pointPack k x,(List.ofFn (d ∘ k.symm),(M,f))))

@[simp] theorem pointPack_get (x : ActiveJoin.Point E) (e : E) :
    (pointPack k x).2.getD (k e).val 0 = x.2 e := by simp [pointPack,Function.comp_apply]

theorem linear_spec (x : ActiveJoin.Point E) (d : E → ℤ) (b a : ℤ) :
    linear (pointPack k x) (List.ofFn (d ∘ k.symm)) b a =
      pointPack k (ActiveJoin.next x (0,d) b a) := by
  simp only [linear,pointPack,List.length_ofFn,ActiveJoin.next,mul_zero,sub_zero,Prod.mk.injEq,true_and]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  simp

theorem cutSum_spec (x : ActiveJoin.Point E) (S : Finset V) :
    cutSum (RuntimeActiveData.net g T ht v k) (pointPack k x) (mask v S) =
      ∑ e ∈ g.cut S, x.2 e := by
  unfold cutSum
  rw [encode_length]
  have h : (List.range m).map (fun i =>
      if (mask v S).getD (record (RuntimeActiveData.net g T ht v k) i).1.1 false =
        (mask v S).getD (record (RuntimeActiveData.net g T ht v k) i).1.2 false then 0
      else (pointPack k x).2.getD i 0) =
      List.ofFn (fun i => if k.symm i ∈ g.cut S then x.2 (k.symm i) else 0) := by
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨e,rfl⟩ := k.surjective i
    simp only [RuntimeActiveData.net,record_spec,asWTAP,mask_get,k.symm_apply_apply,
      Bool.false_eq_true,ite_false,ite_true,pointPack_get,Graph.cut,mem_filter,mem_univ,true_and]
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [ha,hb]
  rw [h,List.sum_ofFn,k.symm.sum_comp (fun e => if e ∈ g.cut S then x.2 e else 0),← sum_filter]
  simp

theorem eval_spec (x : ActiveJoin.Point E) (r : ActiveJoin.Row T E) :
    eval (RuntimeActiveData.net g T ht v k) (pointPack k x) (encodeRow T v k r) =
      ActiveJoin.eval g x r := by
  cases r with
  | lower e => exact pointPack_get k x e
  | upper e =>
    change x.1 - (pointPack k x).2.getD (k e).val 0 = _
    rw [pointPack_get]
    rfl
  | cut S hs =>
    change cutSum (RuntimeActiveData.net g T ht v k) (pointPack k x) (mask v S) - x.1 = _
    rw [cutSum_spec]
    rfl

theorem separate_encode (x : ActiveJoin.Point E) :
    separate (pack g T ht v k x) = (sep g T ht v k x).map (encodeRow T v k) := by
  rcases separate_spec g T ht v k x with ⟨h,_,_⟩ | ⟨e,h,_⟩ | ⟨e,h,_⟩ | ⟨S,h,ho,_⟩
  · simp [sep,h]
  · simp [sep,h,decode,encodeRow]
  · simp [sep,h,decode,encodeRow]
  · simp [sep,h,decode,encodeRow,ho]

theorem probe_spec (M f i : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) :
    probe (rayPack g T ht v k M f x d) i =
      pointPack k (ActiveJoin.probe M i x d) := by
  exact linear_spec k x d ((M : ℤ)^2) i

theorem passes_spec (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) :
    passes (rayPack g T ht v k M f x d) = ActiveJoin.test (sep g T ht v k) M x d := by
  funext i
  unfold passes ActiveJoin.test
  rw [probe_spec]
  change (separate (pack g T ht v k (ActiveJoin.probe M i x d))).isNone = _
  rw [separate_encode]
  cases sep g T ht v k (ActiveJoin.probe M i x d) <;> rfl

theorem index_spec (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) :
    bisectIndex (rayPack g T ht v k M f x d) =
      (ActiveJoin.bisect (ActiveJoin.test (sep g T ht v k) M x d) f 0 (ActiveJoin.high M x)).1 := by
  unfold bisectIndex
  rw [passes_spec]
  exact bisectStep_spec _ _ _ _

theorem violatingRow_spec (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) :
    violatingRow (rayPack g T ht v k M f x d) =
      (sep g T ht v k (ActiveJoin.probe M
        ((ActiveJoin.bisect (ActiveJoin.test (sep g T ht v k) M x d) f 0 (ActiveJoin.high M x)).1+1) x d)).map (encodeRow T v k) := by
  unfold violatingRow
  rw [probe_spec,index_spec]
  exact separate_encode g T ht v k _

theorem snap_spec (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) (r : ActiveJoin.Row T E) :
    snap (rayPack g T ht v k M f x d) (encodeRow T v k r) =
      pointPack k (ActiveJoin.next x (0,d) (ActiveJoin.eval g (0,d) r) (ActiveJoin.eval g x r)) := by
  change linear (pointPack k x) (List.ofFn (d ∘ k.symm))
    (eval (RuntimeActiveData.net g T ht v k) (pointPack k (0,d)) (encodeRow T v k r))
    (eval (RuntimeActiveData.net g T ht v k) (pointPack k x) (encodeRow T v k r)) = _
  rw [eval_spec,eval_spec,linear_spec]

/-- The encoded function is exactly the typed search-and-snap routine;
the typed move's call counter is erased from the raw representation. -/
theorem shoot_spec (M f : ℕ) (x : ActiveJoin.Point E) (d : E → ℤ) :
    shoot (rayPack g T ht v k M f x d) =
      (ActiveJoin.shoot g (sep g T ht v k) M f x d).map
        (fun a => (pointPack k a.y,encodeRow T v k a.row)) := by
  unfold shoot ActiveJoin.shoot
  rw [violatingRow_spec]
  cases h : sep g T ht v k (ActiveJoin.probe M
      ((ActiveJoin.bisect (ActiveJoin.test (sep g T ht v k) M x d) f 0 (ActiveJoin.high M x)).1+1) x d) with
  | none => simp [h]
  | some r => simp [snap_spec,h]

end PCTSP.RuntimeRay

#print axioms PCTSP.RuntimeRay.shoot_spec

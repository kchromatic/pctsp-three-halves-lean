module

public import Uniform.Frontier.TCutMask

@[expose] public section

/-!
The four stack instructions on encoded terminal sets. Matching the
continuations to the odd and even uncrossing lemmas also specifies the
tie rule for each comparison.
-/
namespace WTAP.Frontier.ParityCut
open WTAP.Time WTAP.Local.Separation Flow

variable {V K : Type} {n m : ℕ} [LinearOrder V]
    (G : Graph V K) (w : K → ℕ) (v : V ≃ Fin n) (k : K ≃ Fin m)

theorem tick_cons (g : Net) (f : Frame) (fs : List Frame) (x : Mask) :
    tick g (f :: fs,x) = ((action g f x).1 ++ fs,(action g f x).2) := rfl

theorem tick_empty (fs : List Frame) (x : Mask) :
    tick (encode G w v k) (call (Flow.mask v ∅) :: fs,x) = (fs,Flow.mask v ∅) := by
  rw [tick_cons]
  simp only [action,call,Bool.false_eq_true,ite_false,show (encode G w v k).1 = n from rfl,
    fit_mask,count_mask,Finset.card_empty,decide_true,ite_true,fit_nil v,List.nil_append]

variable {T A : Finset V} {s t : V} (hs : first (Flow.mask v T) = (v s).val)
  (ht : second (Flow.mask v T) = (v t).val)
  (ha : pair (encode G w v k) (Flow.mask v T) = Flow.mask v A)

include hs ht in
theorem remove_mask :
    remove n (Flow.mask v T) = Flow.mask v ((T.erase s).erase t) := by
  rw [remove,hs,ht,erase_mask,erase_mask]

include ha in
theorem tick_call (h : T.Nonempty) (fs : List Frame) (x : Mask) :
    tick (encode G w v k) (call (Flow.mask v T) :: fs,x) =
      if (T ∩ A).card % 2 = 1 then
        (call (remove n (Flow.mask v T)) :: finish (Flow.mask v T) :: fs,[])
      else (call (Flow.mask v (T ∩ A)) :: fork (Flow.mask v T) :: fs,[]) := by
  rw [tick_cons]
  have hn := (Finset.card_pos.mpr h).ne'
  simp only [action,call,Bool.false_eq_true,ite_false,show (encode G w v k).1 = n from rfl,
    fit_mask,count_mask,ha,inside_mask,decide_eq_true_eq,hn,Nat.testBit_zero]
  split <;> rfl

include ha in
theorem tick_fork [Fintype V] (L : Finset V) (fs : List Frame) :
    tick (encode G w v k) (fork (Flow.mask v T) :: fs,Flow.mask v L) =
      (call (Flow.mask v (T ∩ Aᶜ)) :: merge (Flow.mask v T) (Flow.mask v L) :: fs,[]) := by
  rw [tick_cons]
  simp only [action,fork,Bool.false_eq_true,ite_false,ite_true,show (encode G w v k).1 = n from rfl,
    fit_mask,ha,inside_mask,opposite_mask]
  rfl

variable [Fintype K]

theorem improve_mask (A D : Finset V) (R : TCut.Result V) :
    improve (encode G w v k) (Flow.mask v A) (Flow.mask v D) (Flow.mask v R.shore) =
      Flow.mask v (TCut.oddStep (TCut.value G w) A D R).shore := by
  simp only [improve,count_mask,capacity_mask,Bool.and_eq_true,decide_eq_true_eq,
    Finset.card_pos,TCut.oddStep]
  split <;> rfl

include hs ht ha in
theorem tick_finish (R : TCut.Result V) (fs : List Frame) :
    tick (encode G w v k) (finish (Flow.mask v T) :: fs,Flow.mask v R.shore) =
      (fs,Flow.mask v (TCut.oddStep (TCut.value G w) A ((T.erase s).erase t) R).shore) := by
  rw [tick_cons]
  simp only [action,finish,Bool.false_eq_true,ite_false,ite_true,show (encode G w v k).1 = n from rfl,
    fit_mask,ha,remove_mask v hs ht,improve_mask,List.nil_append]

include hs ht ha in
theorem tick_merge [Fintype V] (R Q : TCut.Result V) (fs : List Frame) :
    tick (encode G w v k) (merge (Flow.mask v T) (Flow.mask v R.shore) :: fs,
        Flow.mask v Q.shore) =
      (fs,Flow.mask v (TCut.evenStep (TCut.value G w) A s t R Q).shore) := by
  rw [tick_cons]
  simp only [action,merge,ite_true,show (encode G w v k).1 = n from rfl,
    fit_mask,ha,hs,ht,opposite_mask,project_mask,pick,capacity_mask,
    decide_eq_true_eq,TCut.evenStep,List.nil_append]
  split <;> rfl

#print axioms tick_finish
#print axioms tick_merge
end WTAP.Frontier.ParityCut

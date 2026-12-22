module

public import Uniform.Frontier.Prepare

@[expose] public section


/-!
The amount retained on an edge is capped by the remaining capacity
after all links with smaller keys. Sums, subtraction and comparisons
use binary integers. All enumeration counts come from explicit lists.
-/
namespace WTAP.Frontier.Trimming
open WTAP.Time Raw

def edges (x : Prepared) := x.1.2.1.length
def links (x : Prepared) := x.2.2.2.length
def weight (x : Prepared) (l : ℕ) := x.2.2.2.getD l 0
def priority (x : Prepared) (l : ℕ) := x.2.1.2.1.getD l 0
def pair (x : Prepared) (l : ℕ) := x.2.1.2.2.getD l ([],[])
def onArm (x : Prepared) (l : ℕ) (j : Bool) (e : ℕ) := (armAt (pair x l) j).getD e false

def mass (x : Prepared) (l e : ℕ) :=
  if onArm x l false e || onArm x l true e then weight x l else 0

def earlier (x : Prepared) (l e : ℕ) :=
  ((List.range (links x)).map fun i =>
    if priority x i < priority x l then mass x i e else 0).sum

def keep (x : Prepared) (l e : ℕ) := min (mass x l e) (x.2.2.1 - earlier x l e)

def amounts (x : Prepared) (l : ℕ) := (List.range (edges x)).map (keep x l)

variable (I : Input)

theorem edges_eq : edges (prepare I.raw) = I.e := by
  simp only [edges,prepare_spec,directed,List.length_ofFn]

theorem links_eq : links (prepare I.raw) = I.l := by
  simp only [links,prepare_spec,List.length_ofFn]

theorem weight_eq (l : Fin I.l) : weight (prepare I.raw) l.val = (trimData I).weight l := by
  simp only [weight,prepare_spec,tab_get,trimData]

theorem priority_eq (l : Fin I.l) :
    priority (prepare I.raw) l.val = (trimData I).key l := by
  simp only [priority,prepare_spec,tab_get,trimData]

theorem arm_eq (l : Fin I.l) (j : Bool) (e : Fin I.e) :
    onArm (prepare I.raw) l.val j e.val = (trimData I).onArm l j e := by
  simp only [onArm,pair,prepare_spec,tab_get,trimData]

theorem mass_eq (l : Fin I.l) (e : Fin I.e) :
    mass (prepare I.raw) l.val e.val = (trimData I).mass e l := by
  rw [mass,arm_eq,arm_eq,weight_eq,TrimData.mass]

theorem earlier_eq (l : Fin I.l) (e : Fin I.e) :
    earlier (prepare I.raw) l.val e.val = (trimData I).earlier e l := by
  let t := trimData I
  rw [earlier,links_eq,TrimData.earlier,Finset.sum_filter,
    Codec.tabulate (g := fun j : Fin I.l => if t.key j < t.key l then t.mass e j else 0)
      (fun j => by rw [priority_eq,priority_eq,mass_eq]),List.sum_ofFn]

theorem keep_eq (l : Fin I.l) (e : Fin I.e) :
    keep (prepare I.raw) l.val e.val = (trimData I).keep e l := by
  rw [keep,mass_eq,earlier_eq,TrimData.keep,prepare_spec]
  rfl

theorem amounts_eq (l : Fin I.l) :
    amounts (prepare I.raw) l.val = List.ofFn (fun e => (trimData I).keep e l) := by
  rw [amounts,edges_eq]
  exact Codec.tabulate (keep_eq I l)

#print axioms amounts_eq
end WTAP.Frontier.Trimming

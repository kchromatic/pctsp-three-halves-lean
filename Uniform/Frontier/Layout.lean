module

public import Uniform.Frontier.Rooting

@[expose] public section


/-!
Physical tables for the oriented instance. Vertex labels, original
edge order, original link order and the rational coordinates all have
a specified representation. The cuts still index the original vertices.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time

abbrev Layout := List ℕ × Edges × Edges × List ℚ × List Tape

def relabel (labels : List ℕ) (p : Ends) : Ends :=
  (labels.getD p.1 0,labels.getD p.2 0)

def direct (labels : List ℕ) (c : Tape) (p : Ends) :=
  let q := relabel labels p
  if c.getD p.1 false then q.swap else q

def arcs (labels : List ℕ) (cs : List Tape) (es : Edges) :=
  (List.range es.length).map fun i => direct labels (cs.getD i []) (es.getD i (0,0))

def layout (d : Data) : Layout :=
  let es := d.2.2.2.1
  let ls := d.2.2.2.2
  let cs := cutsTable d.1 es
  let labels := ranks (depths d.1 cs)
  (labels,arcs labels cs es,ls.map (fun p => relabel labels p.1),ls.map Prod.snd,cs)

def orientInput (x : Tape) := layout (parse x).1

noncomputable section
def labels (I : Input) := List.ofFn fun v => (perm I v).val
def directed (I : Input) := List.ofFn fun e => (((tree I).src e).val,((tree I).dst e).val)
def endpoints (I : Input) := List.ofFn fun l => label (tips I l)
def shores (I : Input) := List.ofFn fun e : Fin I.e => cutBits I.n (graph I.T) e.val

theorem labels_eq (I : Input) :
    ranks (depths I.n (cutsTable I.n (graph I.T))) = labels I := by
  rw [depths_spec,ranks_spec]
  rfl

theorem relabel_eq (I : Input) (p : Bool → Fin I.n) :
    relabel (labels I) (label p) = label (fun j => perm I (p j)) := by
  simp only [relabel,labels,label,tab_get]

theorem direct_eq (I : Input) (e : Fin I.e) :
    direct (labels I) (cutBits I.n (graph I.T) e.val) (label (I.T e)) =
      (((tree I).src e).val,((tree I).dst e).val) := by
  rw [direct,relabel_eq]
  change (if parentBit I e then _ else _) = _
  simp only [tree]
  cases h : parentBit I e <;> rfl

theorem arcs_eq (I : Input) :
    arcs (labels I) (shores I) (graph I.T) = directed I := by
  rw [arcs,show (graph I.T).length = I.e from List.length_ofFn]
  apply Codec.tabulate
  intro i
  rw [shores,tab_get,graph_get]
  exact direct_eq I i

theorem layout_spec (I : Input) :
    layout (data I) = (labels I,directed I,endpoints I,List.ofFn I.r,shores I) := by
  let ls := List.ofFn (fun j => (label (I.ends j),I.r j))
  change (ranks (depths I.n (cutsTable I.n (graph I.T))),
    arcs (ranks (depths I.n (cutsTable I.n (graph I.T)))) (cutsTable I.n (graph I.T)) (graph I.T),
    ls.map (fun p => relabel (ranks (depths I.n (cutsTable I.n (graph I.T)))) p.1),
    ls.map Prod.snd,cutsTable I.n (graph I.T)) = _
  rw [labels_eq,show cutsTable I.n (graph I.T) = shores I from cutsTable_eq I,arcs_eq]
  simp only [ls,List.map_ofFn,Function.comp_def,relabel_eq]
  rfl

theorem orientInput_spec (I : Input) :
    orientInput I.raw = (labels I,directed I,endpoints I,List.ofFn I.r,shores I) := by
  rw [orientInput,parse_eq]
  exact layout_spec I

#print axioms orientInput_spec
end
end WTAP.Frontier.Raw

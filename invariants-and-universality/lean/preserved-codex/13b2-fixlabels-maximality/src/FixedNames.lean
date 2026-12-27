import FixedMaximal
/-! Ground parameters are genuine check names. The graph slot is the
edge name itself, whose valuation depends on the first generic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

noncomputable def label (V : ZFCModel.{0}) (x : V.obj) : V.obj :=
  (labels_total V (pres V).carrier x).choose

theorem label_checked (V : ZFCModel.{0}) (x : V.obj) :
    Checked V (pres V).carrier x (label V x) :=
  (labels_total V (pres V).carrier x).choose_spec

noncomputable def params (A : Stock V) (N d r D R : V.obj) : ℕ → V.obj :=
  push N (push (label V A.Q) (push (label V d) (push (label V r)
    (push (label V D) (push (label V R) (V.env (label V V.omega)))))))

variable {G : Set V.obj} (g : Generic (first V) G)

theorem label_eval (x : V.obj) : g.name (label V x) = (emb g).j x :=
  (check_eq (pres V) g (label_checked V x)).symm

def Evaluated (A : Stock V) (N d r D R : V.obj) :=
  let j := (emb g).j
  Decoded (refresh A g) (g.name N) (j d) (j r) (j D) (j R)

theorem evaluate (A : Stock V) (N d r D R : V.obj) :
    assertion.holds g.mem (g.name ∘ params A N d r D R) ↔ Evaluated g A N d r D R := by
  let s := g.name ∘ params A N d r D R
  have q : s 1 = (refresh A g).Q := label_eval g _
  have o : s 6 = (Ext g).omega := label_eval g V.omega
  have e := holds_assertion (refresh A g) s q o
  have u : s 2 = (emb g).j d := label_eval g d
  have v : s 3 = (emb g).j r := label_eval g r
  have w : s 4 = (emb g).j D := label_eval g D
  have z : s 5 = (emb g).j R := label_eval g R
  rw [u,v,w,z] at e
  exact e

theorem witnessed (A : Stock V) (N d r D R : V.obj) :
    Evaluated g A N d r D R ↔
      ∃ a ∈ G, Forces (first V) (params A N d r D R) assertion a :=
  (evaluate g A N d r D R).symm.trans (g.truth _ _)

theorem interpreted (A : Stock V) (N d r D R : V.obj) :
    Evaluated g A N d r D R ↔
      ∃ a ∈ G, Interpret V (pres V).edges (params A N d r D R) assertion a :=
  (evaluate g A N d r D R).symm.trans (satisfaction (pres V) g _ _)

end IU13B2.Dyadic.FixLabels

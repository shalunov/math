import IU4102RestrictedHidden
import IU4102RestrictedWitness
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage
open IU4101LookupBank IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

namespace Hidden

/-- The two allowed positions of a variable family of integers are the
retained rows of a restriction, or the triple lengths in a label. -/
def renderCell (n z : N M) :=
  cp (lo z) (cp (field n (lo (hi z))) (hi (hi z)))

def collectCell (_ : M.obj) (z : N M) :=
  renderCell (lo (lo z)) (look (hi (lo z)) (hi z))

theorem cell_code : Internal (collectCell (M:=M)) := by
  intro Γ A d z _ dz
  let r := dz.lo.hi.look dz.hi
  exact r.lo.cp ((field_code dz.lo.lo r.hi.lo).cp r.hi.hi)

def evalDown (n v : N M) :=
  IU4101RenderVectors.collect collectCell M.empty (cp n v) (lo v)

def evalUp (n v : N M) :=
  tab (lo v) (fun j => cp (field n (lo (look v j))) (hi (look v j)))

theorem down_code {n v : Γ → N M} (dn : Num A n) (dv : Num A v) :
    Num A (fun t => evalDown (n t) (v t)) :=
  IU4101RenderVectors.collect_code cell_code (V.const _) (dn.cp dv) dv.lo

theorem up_code {n v : Γ → N M} (dn : Num A n) (dv : Num A v) :
    Num A (fun t => evalUp (n t) (v t)) :=
  let r := dv.up.look (Num.norm (V.last A))
  dv.lo.tab ((field_code dn.up r.lo).cp r.hi)

def down (r l a b c v : N M) := cp 0 (cp r (cp l (cp a (cp b (cp c v)))))
def up (r l a b c v : N M) := cp 1 (cp r (cp l (cp a (cp b (cp c v)))))

def eval (n z : N M) :=
  let r := lo (hi z)
  let l := lo (hi (hi z))
  let a := lo (hi (hi (hi z)))
  let b := lo (hi (hi (hi (hi z))))
  let c := lo (hi (hi (hi (hi (hi z)))))
  let v := hi (hi (hi (hi (hi (hi z)))))
  if lo z = 0 then edgeWord r l (cp a (cp b (cp c (evalDown n v))))
  else edgeWord r (cp a (cp b (cp c (evalUp n v)))) l

theorem eval_code {n z : Γ → N M} (dn : Num A n) (dz : Num A z) :
    Num A (fun t => eval (n t) (z t)) := by
  let r := dz.hi.lo
  let l := dz.hi.hi.lo
  let a := dz.hi.hi.hi.lo
  let b := dz.hi.hi.hi.hi.lo
  let c := dz.hi.hi.hi.hi.hi.lo
  let v := dz.hi.hi.hi.hi.hi.hi
  let low := a.cp (b.cp (c.cp (down_code dn v)))
  let high := a.cp (b.cp (c.cp (up_code dn v)))
  exact Num.cond (dz.lo.eq (Num.const 0)) (field_word_code r l.lo l.hi low.lo low.hi)
    (field_word_code r high.lo high.hi l.lo l.hi)

theorem eval_down (r l a b c v n : N M) :
    eval n (down r l a b c v) = edgeWord r l (cp a (cp b (cp c (evalDown n v)))) := by
  simp only [eval,down,lo_cp,hi_cp,ite_true]

theorem eval_up (r l a b c v n : N M) :
    eval n (up r l a b c v) = edgeWord r (cp a (cp b (cp c (evalUp n v)))) l := by
  simp only [eval,up,lo_cp,hi_cp,nz,ite_false]

def atIndex (mode w n j : N M) :=
  if mode = 0 then address w n j else eval n (pattern w j)

theorem at_code {p w n j : Γ → N M} (dp : Num A p) (dw : Num A w)
    (dn : Num A n) (dj : Num A j) :
    Num A (fun t => atIndex (p t) (w t) (n t) (j t)) :=
  Num.cond (dp.eq (Num.const 0)) (address_code dw dn dj) (eval_code dn (dw.look dj).lo)

def Valid (mode w n : N M) :=
  (∀ j : N M, j < lo w → n ≤ atIndex mode w n j) ∧
  ∀ j k : N M, j < lo w → k < lo w → atIndex mode w n j = atIndex mode w n k → j = k

theorem valid_code {p w n : Γ → N M} (dp : Num A p) (dw : Num A w) (dn : Num A n) :
    D A (fun t => Valid (p t) (w t) (n t)) := by
  apply D.and
  · apply D.allN
    let j := Num.norm (V.last A)
    let y := at_code dp.up dw.up dn.up j
    exact (j.lt dw.up.lo).imp ((dn.up.eq y).or (dn.up.lt y))
  apply D.allN
  apply D.allN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  exact (j.lt dw.up.up.lo).imp ((k.lt dw.up.up.lo).imp
    (((at_code dp.up.up dw.up.up dn.up.up j).eq (at_code dp.up.up dw.up.up dn.up.up k)).imp (j.eq k)))

end Hidden

def HiddenLookup (r : Real M) : Prop :=
  ∀ w b cutoff : N M, (∀ n : N M, cutoff < n → Hidden.Valid 1 w n) →
    ∃ n : N M, b < n ∧ cutoff < n ∧
      ∀ j : N M, j < lo w → bit r (Hidden.eval n (pattern w j)) = desired w j

#print axioms Hidden.eval_code
#print axioms Hidden.valid_code
end IU4102PreparedSplit

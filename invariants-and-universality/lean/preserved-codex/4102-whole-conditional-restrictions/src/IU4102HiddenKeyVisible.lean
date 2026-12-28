import IU4102HiddenKeyTrial
import IU4102HiddenKeySchedule
import IU4102HiddenKeyPlace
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
open IU4101DualSuccessorPlacement IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

open IU4101OrderedNumericWords IU4101MixedLookup IU4101LowerFamilyPlacement
namespace Hidden

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}
variable {a b u z j : N M}

variable {cut W : N M}

/-- Every requested free lower word retains a new, recognizable integer.
The whole marker and upper-witness word is rendered beside that integer. -/
theorem Body.detect (au : active s.P u) (sr : sRank b = u) (rr : rRank b = z)
    (body : Body s H d u a b cut W) (hit : HasKey s d u b cut U)
    (big : triples b < n) :
    let rows := fun V => rowsOf s d (refill b cut n) V
    n ≤ rows U ∧ ∀ V, rows U = rows V → render s d u z U W = render s d u z V W := by
  intro rows
  obtain ⟨p,hp,cp',seen⟩ := hit
  obtain ⟨j,hj,read⟩ := (selected_read s d u b U p).mpr ⟨hp,seen⟩
  have eq (V : N M) (jl : j < lo (selected s d u b V)) :
      let l := look (selected s d u b V) j
      lo (hi (look (rows V) j)) = IU4101LookupBank.field n (tagNumber b cut l) ∧
      hi (hi (look (rows V) j)) = render s d u z V (hi (hi (oldTriple b l))) := by
    rw [show look (rows V) j = _ from (refilled_read s au sr rr d cut V n).2 _ jl]
    simp only [renderCell,renderTag,lo_cp,hi_cp,and_self]
  have old := eq U hj
  dsimp only at old
  rw [read,variable_number cp',(body.extra p hp cp').2] at old
  have occurs : n ≤ lo (hi (look (rows U) j)) := by rw [old.1]; exact leP _ _
  refine ⟨ll occurs (ll (lo_le_self _) (ll (hi_le_self _) (look_le_self _ _))),?_⟩
  intro V same
  have jl : j < lo (selected s d u b V) := by
    rw [←(refilled_read s au sr rr d cut V n).1]
    change j < lo (rows V)
    rw [←same]
    exact (refilled_read s au sr rr d cut U n).1.symm ▸ hj
  let l := look (selected s d u b V) j
  have bound : l < lo (triples b) := ((selected_read s d u b V _).mp ⟨j,jl,rfl⟩).1
  have next' := eq V jl
  have belongs : cut ≤ l := by
    apply (IU823FO.total cut l).resolve_right
    intro lt
    have num := next'.1
    rw [fixed_number lt,←same] at num
    have small : lo (hi (oldTriple b l)) < n :=
      llt (ll (lo_le_self _) (ll (hi_le_self _) (look_le_self _ _))) big
    exact nlt occurs (num.symm ▸ small)
  have new := next'.2
  rw [(body.extra l bound belongs).2,←same] at new
  exact old.2.symm.trans new

theorem Body.lower_test (au : active s.P u) (sr : sRank b = u) (rr : rRank b = z)
    (body : Body s H d u a b cut W) {L : N M} (hit : HasKey s d u b cut (hi L))
    (big : triples b < n) :
    let addr := fun K => eval n (lower s d u z b cut K)
    n ≤ addr L ∧ ∀ K, addr L = addr K →
      lo L = lo K ∧ render s d u z (hi L) W = render s d u z (hi K) W := by
  intro addr
  have test := Body.detect s au sr rr body hit big
  have read (K : N M) : addr K = edgeWord z (lo K)
      (cp (integer (refill b cut n)) (cp (parentAt s d u z (refill b cut n) (hi K))
        (cp (render s d u z (hi K) (main (refill b cut n))) (rowsOf s d (refill b cut n) (hi K))))) := by
    obtain ⟨e,f,_⟩ := refilled b cut n
    rw [show addr K = _ from eval_lower s au sr rr d cut K n,
      fields_trial s (e.trans sr) (f.trans rr)]
  constructor
  · rw [read]
    apply ll _ (edge_bound _ _ _).2
    rw [hi_cp]
    exact ll test.1 (ll (cpR _ _) (cpR _ _))
  intro K e
  rw [read,read] at e
  obtain ⟨_,labels,all⟩ := edge_inj e
  exact ⟨labels,test.2 _ (cp_inj (cp_inj (cp_inj all).2).2).2⟩

def upper (s : Setting M) (d i : M.obj) (b cut l : N M) :=
  up (rankIndex s.P i) (trial s d i l (physicalWord s.P b)) (integer b)
    (optionalParentLabel b) (lo (main b)) (lengths b cut)

theorem upper_code (d i : M.obj) (b cut : N M) {l : Γ → N M} (dl : Num A l) :
    Num A (fun t => upper s d i b cut (l t)) :=
  (Num.const 1).cp ((Num.const _).cp ((trial_code s d i dl (Num.const _)).cp (Num.const _)))

theorem eval_upper (d i : M.obj) (b cut l n : N M) :
    eval n (upper s d i b cut l) = edgeWord (rankIndex s.P i) (physicalLabel (refill b cut n))
      (trial s d i l (physicalWord s.P (refill b cut n))) := by
  rw [upper,eval_up,refilled_label,refilled_word]

theorem Body.upper_large (body : Body s H d u a b cut W) (j : M.obj) (l n : N M) :
    n ≤ eval n (upper s d j b cut l) := by
  rw [eval_upper]
  apply ll _ (edge_bound _ _ _).1
  let v := refill b cut n
  have vc : cut < lo (triples v) := (refilled b cut n).2.2.2.2.2.symm ▸ body.more
  have num : lo (look (hi (hi (hi (physicalLabel v)))) cut) = plus n cut := by
    rw [(label_fields _).2.2.2.2 _ vc,tripleNumberLength,lo_cp]
    exact (refilled_row b cut n body.more).2.1.trans
      (variable_number (IU823FO.refl _) _ _)
  have large : n ≤ lo (look (hi (hi (hi (physicalLabel v)))) cut) := by rw [num]; exact leP _ _
  exact ll large (ll (lo_le_self _) (ll (look_le_self _ _) (ll (hi_le_self _) (hi_le_self _))))

end Hidden
#print axioms Hidden.Body.detect
#print axioms Hidden.Body.lower_test
#print axioms Hidden.Body.upper_large
end IU4102PreparedSplit

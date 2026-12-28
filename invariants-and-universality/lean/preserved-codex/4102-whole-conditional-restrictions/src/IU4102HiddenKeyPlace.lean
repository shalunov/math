import IU4102NewClassPlace
import IU4102HiddenKeyBody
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

theorem initial_positions {P : N M → Prop} (dp : TestCode P)
    {n : N M} (le : cut ≤ n) (iff : ∀ j, j < n → (P j ↔ j < cut)) :
    lo (positions P n) = cut ∧ ∀ j, j < cut → look (positions P n) j = j := by
  have e : positions P n = positions P cut := by
    let R (m : N M) := cut ≤ m → m ≤ n → positions P m = positions P cut
    have code : D (base M) (fun t => R (asN M t)) := by
      let i := Num.norm (V.root M)
      exact (((Num.const cut).eq i).or ((Num.const cut).lt i)).imp
        (((i.eq (Num.const n)).or (i.lt (Num.const n))).imp
          ((positions_code dp i).eq (Num.const _)))
    apply D.ind (r:=R) code _ _ n le (IU823FO.refl _)
    · rintro (eq|lt) _
      · rw [eq]
      exact (lt0 _ lt).elim
    intro j ih cj jn
    rcases cj with eq|lt
    · rw [eq]
    have small := Sle.mp jn
    have no : ¬ P j := fun p => nlt (ltS.mp lt) ((iff j small).mp p)
    rw [pos_succ dp,ite_eq_right no]
    exact ih (ltS.mp lt) (.inr small)
  rw [e]
  exact all_positions dp _ fun j hj => (iff j (tll hj le)).mpr hj

theorem variable_number {j cut : N M} (le : cut ≤ j) (a n : N M) :
    IU4101LookupBank.field n (tagNumber a cut j) = plus n j := by
  simp only [tagNumber,ite_eq_right (nlt le),variableField,IU4101LookupBank.field,lo_cp,hi_cp,nz,ite_false]

theorem fixed_number {j cut : N M} (lt : j < cut) (a n : N M) :
    IU4101LookupBank.field n (tagNumber a cut j) = lo (hi (oldTriple a j)) := by
  simp only [tagNumber,ite_eq_left lt,constField,IU4101LookupBank.field,lo_cp,hi_cp,ite_true]

theorem Body.placed (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (body : Body s H d (rankIndex s.P k) (full s d i m) b cut W)
    (sib : Siblings M.omega s.P.a s.L s.W i m.v l.v)
    (eq : realize s.P s.B s.C s.E d (full s d i l) = realize s.P s.B s.C s.E d (refill b cut n)) :
    Restricted s H d d k i m l ∧ lo (hi (oldTriple (full s d i l) cut)) = plus n cut := by
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let a := full s d i m
  let v := full s d i l
  let w := keptAt s H d u a
  obtain ⟨sr,rr,_,sc,mn,len⟩ := refilled b cut n
  obtain ⟨x,y⟩ := full_ranks s ia pr d m
  have record : recordPart (refill b cut n) =
      cp (integer a) (cp (main a) (triples (refill b cut n))) := by
    rw [← body.scalar,← body.word,← sc,← mn]
    unfold integer main triples
    rw [IU4101DenseMixed.pair_split,IU4101DenseMixed.pair_split]
  have eq' : realize s.P s.B s.C s.E d v =
      recordAt s.P s.B s.C s.E d u z (cp (integer a) (cp (main a) (triples (refill b cut n)))) := by
    rw [←record]
    unfold IU4101PhysicalCandidate.realize at eq
    rw [sr,rr,body.source,body.target,x,y] at eq
    exact eq
  obtain ⟨scalar,word,len',read⟩ := realize_code_fields s (full_ranks s ia pr d l) eq'
  have length : lo (triples v) = lo (triples b) := len'.trans len
  have field (j : N M) (hj : j < lo (triples b)) :
      symbolAt s.P s.B s.C s.E d u (lo (oldTriple v j)) =
        symbolAt s.P s.B s.C s.E d u (lo (oldTriple b j)) ∧
      lo (hi (oldTriple v j)) = IU4101LookupBank.field n (tagNumber b cut j) ∧
      Cross s.P s.B s.C s.E d d z (hi (hi (oldTriple v j))) (hi (hi (oldTriple b j))) := by
    obtain ⟨e,t,g⟩ := read j (length.symm ▸ hj)
    obtain ⟨r₀,r₁,r₂⟩ := refilled_row b cut n hj
    exact ⟨e.trans (congrArg (symbolAt s.P s.B s.C s.E d u) r₀),t.trans r₁,r₂ ▸ g⟩
  have shape (j : N M) (hj : j < lo (triples v)) : KeptBy s H d u v j ↔ j < cut := by
    unfold KeptBy
    rw [(field j (length ▸ hj)).1]
    rcases split_lt j cut with lt|le
    · rw [body.before j lt]
      exact iff_of_true (kept_old s H d u a (body.count.symm ▸ lt)).2 lt
    exact iff_of_false (body.extra j (length ▸ hj) le).1 (nlt le)
  obtain ⟨count,read'⟩ := initial_positions (kept_by_code s H d u v)
    (n:=lo (triples v)) (cut:=cut) (by rw [length]; exact .inr body.more) shape
  have parent := parent_same s ia pr sib H d
  have adj := adj_self s hd ia pr
  refine ⟨restricted_of_fields s ia pr ⟨scalar.symm,parent.1,parent.2,
    match_self s adj sub (IU4101Lock.cross_reverse word),body.count.trans count.symm,?_⟩,
    (field cut body.more).2.1.trans (variable_number (IU823FO.refl _) b n)⟩
  intro j hj
  have lt := body.count ▸ hj
  change TripleMatch s H d d u z a v (look w j) (look (positions (KeptBy s H d u v) (lo (triples v))) j)
  rw [read' _ lt]
  have g := field j (IU823FO.trans lt body.more)
  rw [fixed_number lt,body.before j lt] at g
  exact ⟨g.1.symm,g.2.1.symm,match_self s adj sub (IU4101Lock.cross_reverse g.2.2)⟩

end Hidden
#print axioms Hidden.initial_positions
#print axioms Hidden.Body.placed
end IU4102PreparedSplit

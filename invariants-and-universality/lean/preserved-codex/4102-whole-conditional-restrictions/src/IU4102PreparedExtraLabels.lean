import IU4102PreparedExtraClasses
import IU4102ProjectCarry

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerOwnership IU4101ParentWordLift
open IU4101NumericBorel IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101TwoSortStage IU4101LimitActualPath Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j w p q : M.obj} {m n l r u z a b y y' : N M}

variable {U Y : M.obj}

/-- The third label is a projection onto equality of all restrictions
to the matched upper alphabet when there are no private split letters.
Its fibres are infinite precisely when some second class is local. -/
theorem extra_labels (act : Actual s h D₀) (ad : IU4102.AD M.omega) (e : Earlier s h d t k)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (move : DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y)
    (gp : IU4103.maps p M.omega M.omega)
    (common : M.mem j s.P.a → ¬ Private (bookOf s h) d t k → ∀ (m : N M) b,
      IU4102.rel U i m.v b → MemberPair p p q q b b →
      ∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n) :
    ∃ f, ClassLabels M.omega s.P.a s.L s.W j f
      (¬ Private (bookOf s h) d t k ∧ LocalOnly s h d t k i) ∧ ExtraBits Y j p q f ∧
      (M.mem j s.P.a → ¬ Private (bookOf s h) d t k →
        ∀ (m n : N M) (b c : M.obj), IU4102.rel U j m.v b → IU4102.rel U j n.v c →
        (InGroup f b c ↔ Restricted s (extraAlphabet s h d t k i) d d i j m n)) := by
  let flag := ¬ Private (bookOf s h) d t k ∧ LocalOnly s h d t k i
  by_cases ja : M.mem j s.P.a
  · by_cases priv : Private (bookOf s h) d t k
    · obtain ⟨f,_,lab,_⟩ := inactive_labels s ad j flag False
      refine ⟨f,lab,?_,fun _ no => (no priv).elim⟩
      rintro b c l ⟨x,bx,cx⟩ _
      cases lab.unique (fun g => g.1 priv) _ _ _ bx cx
      exact Iff.rfl
    have ia := s.trees.height.1 _ ja _ (IU4103.succMem ij)
    obtain ⟨g,lg,orig⟩ := (extra_classes s h act e ja ki ij priv).labels
    obtain ⟨f,lf,carry⟩ := carry_classes s ja move.per lg
    have read (m n : N M) (b c : M.obj)
        (mb : IU4102.rel U j m.v b) (nc : IU4102.rel U j n.v c) :
        InGroup f b c ↔ Restricted s (extraAlphabet s h d t k i) d d i j m n :=
      (carry_group s ja move.per lg lf carry mb nc).trans (orig m n)
    refine ⟨f,lf,?_,fun _ _ => read⟩
    intro b c l grp pair
    obtain ⟨x,bx,cx⟩ := grp
    obtain ⟨y,z,ly,lz,sharedClass⟩ := pair
    obtain ⟨m,mb⟩ := move.per.ontoAt ja (IU4103.typed lf.labels bx).1
    obtain ⟨n,nc⟩ := move.per.ontoAt ja (IU4103.typed lf.labels cx).1
    obtain ⟨r,rl⟩ := move.per.ontoAt ia (IU4103.typed gp ly).1
    let m' : N M := ⟨m,(move.per.types mb).2.1⟩
    let n' : N M := ⟨n,(move.per.types nc).2.1⟩
    let r' : N M := ⟨r,(move.per.types rl).2.1⟩
    have eq := (read m' n' b c mb nc).mp ⟨x,bx,cx⟩
    obtain ⟨_,mate⟩ := common ja priv r' l rl ⟨y,z,ly,lz,sharedClass⟩
    have over := restricted_over_extra s h ia ki priv mate
    have bits := restricted_link s h act ja ij eq over (r:=r') ⟨rfl,rfl,fun _ _ => rfl⟩
    exact (move.link s.P.H ij mb rl).symm.trans (bits.trans (move.link s.P.H ij nc rl))
  obtain ⟨f,_,lab,_⟩ := inactive_labels s ad j flag False
  refine ⟨f,lab,?_,fun ja' => (ja ja').elim⟩
  have off (b l : M.obj) : ¬ LinkBit Y j b l :=
    fun ⟨_,⟨_,jy,_⟩,_⟩ => ja (IU4103.typed move.target.family jy).1
  exact fun _ _ _ _ _ => iff_of_false (off _ _) (off _ _)

#print axioms extra_labels
end IU4102PreparedSplit

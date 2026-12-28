import IU4102NewClassSource
import IU4102IncidentBits

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 86000000
set_option maxRecDepth 22000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

open IU4101RankLabelledDemands IU4101PhysicalInteger IU4101PhysicalWordSemantics
open IU4101RecordPayloadIdentity IU4101CanonicalDemandTransfer IU4101UpperSemanticPlacement
open IU4101CanonicalRawPoint IU4101OrderedNumericWords IU4101PhysicalMainWindow
open IU4101MixedPhysicalPlacement IU4101ActualMixedChild IU4101LookupBank IU4101MarkerOwnership
variable {K : M.obj} {low up downBits upBits part bound W : N M}
variable {R T Y Z f f' y : M.obj} {low' up' guard : N M}

theorem AlignedSplit.on_list
    (pair : AlignedSplit s h d t k R T Y Z c c')
    (list : SourceList R k low low')
    (onL : ∀ x, x < lo low → Incident c (look low x).v) :
    ∀ x, x < lo low' → Over s (shared (bookOf s h) d t k) d k
      (hi (term (bookOf s h) d k (look low' x))) := by
  intro x hx
  have hl := list.len ▸ hx
  obtain ⟨u,ux⟩ := onL x hl
  obtain ⟨v,uv⟩ := IU4103.total pair.second.labels (IU4103.typed pair.first.labels ux).1
  obtain ⟨b,bv⟩ := pair.right.per.ontoAt pair.prior.here (IU4103.typed pair.second.labels uv).2
  let r : N M := ⟨b,(pair.right.per.types bv).2.1⟩
  exact same_onShared _ ((pair.exactView _ r _ _ (list.slot x hl) bv).mp ⟨u,ux,uv⟩)

theorem shield_expand {bound' : N M} (g : Shields R i bound guard) (le : guard ≤ bound') :
    Shields R i bound bound' := fun _ _ e h => ll (g _ _ e h) le

/-- Moved-coordinate production. The lower list indexes common vertices.
On a shared class the upper list can prescribe distinct extra classes
on the singleton side. The opposite class is fresh at the same time. -/
theorem RestrictedPair.produce (act : Actual s h D₀)
    (pair : RestrictedPair s h d t k i j R T Y Z c c' p p' q q' f f')
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (common : Prop) (kind : ¬ common → LocalOnly s h d t k i)
    (onL : ∀ x, x < lo low → Incident c (look low x).v)
    (distinctL : ∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y)
    (onU : ∀ x, x < lo up → M.mem j s.P.a ∧ (common → ¬ Private (bookOf s h) d t k))
    (distinctU : ∀ x y, x < lo up → y < lo up → x ≠ y →
      look up x ≠ look up y ∧ (common → ¬ InGroup f (look up x).v (look up y).v))
    (m downBits upBits part bound : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      Untouched p bound n ∧ MovedBits Y i j low up downBits upBits n ∧
      (MemberPair p p q q n.v n.v ↔ common) ∧
      (common → ∃ r : N M, MemberPair p p' q q' n.v r.v ∧ Untouched p' bound r ∧
        Siblings M.omega s.P.a s.L s.W i m.v r.v ∧
        ∀ x, x < lo low → ∀ v, SharedIndex c c' (look low x).v v →
          (LinkBit Z i r.v v ↔ IU823FO.bool (look downBits x) = 1)) := by
  have L := pair.split.left.per
  have R' := pair.split.right.per
  have e := pair.split.prior
  obtain ⟨v,vm⟩ := L.ontoAt ia m.ok
  let a : N M := ⟨v,(L.types vm).2.1⟩
  obtain ⟨dn,dnL⟩ := pull_list s L low (i:=k) (fun _ _ => e.here)
  obtain ⟨dh,dhL⟩ := pull_list s L up (i:=j) (fun x hx => (onU x hx).1)
  have on := pair.split.on_list s h dnL onL
  have dl := dnL.distinct s L distinctL
  have present (x : N M) (hx : x < lo dh) : M.mem j s.P.a := (onU x (dhL.len ▸ hx)).1
  obtain ⟨g,shieldL⟩ := shield s L ia bound
  by_cases hc : common
  · obtain ⟨g',shieldR⟩ := shield s R' ia bound
    have demand : ClassTargets s h (shared (bookOf s h) d t k)
        (extraAlphabet s h d t k i) d k i j dn dh := by
      refine ⟨on,dl,present,?_⟩
      intro x y hx hy ne eq
      have hx' := dhL.len ▸ hx
      have hy' := dhL.len ▸ hy
      exact (distinctU x y hx' hy' ne).2 hc ((pair.extraLeft ((onU _ hx').2 hc)
        _ _ _ _ (dhL.slot _ hx') (dhL.slot _ hy')).mpr eq)
    obtain ⟨l,z,sib,_,_,fresh,fresh',hit,bits,_⟩ :=
      common_class s h act e ia ki ij demand a downBits upBits part (plus g g')
    obtain ⟨y,ly⟩ := L.defined ia l.ok
    obtain ⟨u,zu⟩ := R'.defined ia z.ok
    let n : N M := ⟨y,(L.types ly).2.2⟩
    let r : N M := ⟨u,(R'.types zu).2.2⟩
    have near : Siblings M.omega s.P.a s.L s.W i m.v n.v :=
      (L.siblingsIff s.P.H s.trees vm ly).mp sib
    have cross := (pair.classes.exactCross l z n.v r.v ly zu).mpr hit
    have read := bits.moved s h act pair.split.left ki ij dnL dhL (n:=n) ly
    refine ⟨n,near,fresh.untouched s L pair.classes.exactLeft (shield_expand shieldL (leP _ _)) ly,
      read,iff_of_true ((pair.classes.common_iff s h pair.split ly).mpr ⟨z,hit⟩) hc,
      fun _ => ⟨r,cross,fresh'.untouched s R' pair.classes.exactRight
        (shield_expand shieldR (leQ _ _)) zu,
      near.trans (pair.split.restrictedSiblings s h act ia ki ly zu hit),?_⟩⟩
    intro x hx t shared'
    exact (pair.typed.2.2.2.2.1 _ _ _ _ cross shared').symm.trans (read.1 x hx)
  have demand := ClassTargets.whole s h act e.left ij on dl present
    (dhL.distinct s L (fun _ _ hx hy ne => (distinctU _ _ hx hy ne).1))
  obtain ⟨l,sib,_,fresh,alone,bits⟩ :=
    local_class s h act e ia ki ij (kind hc) demand a downBits upBits part g
  obtain ⟨y,ly⟩ := L.defined ia l.ok
  let n : N M := ⟨y,(L.types ly).2.2⟩
  exact ⟨n,(L.siblingsIff s.P.H s.trees vm ly).mp sib,
    fresh.untouched s L pair.classes.exactLeft shieldL ly,
    bits.moved s h act pair.split.left ki ij dnL dhL ly,
    iff_of_false (fun yes => alone ((pair.classes.common_iff s h pair.split ly).mp yes)) hc,
    fun yes => (hc yes).elim⟩

#print axioms AlignedSplit.on_list
#print axioms RestrictedPair.produce

end IU4102PreparedSplit

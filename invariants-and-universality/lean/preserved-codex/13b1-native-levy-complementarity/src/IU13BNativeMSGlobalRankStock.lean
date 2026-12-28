import IU13BNativeMSGlobalLegalPositive
import IU13BNativeMSPairProjection

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def EarlierWeakCandidate (M : ZFCModel.{0}) (s t : M.obj) :=
  ∃ j n z a k m z' a', WeakStageKey M s j n z a ∧ WeakStageKey M t k m z' a' ∧
    M.mem j k ∧ M.mem n m ∧ same M n z z' ∧ same M n a a'

def WeakLabelRankEdge (M : ZFCModel.{0}) (x y : M.obj) :=
  ∃ s t a b, x = M.ordered t b ∧ y = M.ordered s a ∧
    EarlierWeakCandidate M s t ∧ M.sub a b

theorem earlier_weak_candidate_trans {π H l r s t u : M.obj}
    (uStage : ∃ i n z a, WeakStageKey M u i n z a ∧
      WeakCandidateStage M π H l r M.omega i n z a)
    (h : EarlierWeakCandidate M s t) (p : EarlierWeakCandidate M t u) :
    EarlierWeakCandidate M s u := by
  obtain ⟨j,n,z,a,k,m,z',a',hs,ht,jk,nm,sz,sa⟩ := h
  obtain ⟨k',m',w,b,i,v,w',b',ht',hu,ki,mv,tz,ta⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique ht ht'
  obtain ⟨i',v',w'',b'',hu',good⟩ := uStage
  obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique hu hu'
  refine ⟨_,_,_,_,_,_,_,_,hs,hu,
    M.omega_ord.2.1 _ good.1 _ ki _ jk,M.omega_ord.2.1 _ good.2.1 _ mv _ nm,?_,?_⟩
  · exact fun h hn => (sz _ hn).trans (tz _ (M.omega_ord.2.1 _
      (M.omega_ord.1 _ good.2.1 _ mv) _ nm _ hn))
  · exact fun h hn => (sa _ hn).trans (ta _ (M.omega_ord.2.1 _
      (M.omega_ord.1 _ good.2.1 _ mv) _ nm _ hn))

theorem actual_weak_global_rank_stock {S C V : M.obj}
    (cm : M.Map C S V) :
    ∃ N R, (∀ s b, M.mem (M.ordered s b) N ↔ M.mem s S ∧ M.mem b (M.app C s)) ∧
      (∀ x, M.mem x N → ∃ s b, x = M.ordered s b ∧ M.mem s S ∧ M.mem b (M.app C s)) ∧
      M.Rel N N R (WeakLabelRankEdge M) := by
  obtain ⟨P,p⟩ := M.cartesian S (M.sUnion V)
  obtain ⟨N,n⟩ := M.cut P (M.env C)
    (fun q => ∃ s b D, q 0 = M.ordered s b ∧ M.atPair (q 1) s D ∧ M.mem b D)
    (by sets16410)
  change ∀ x, M.mem x N ↔ M.mem x P ∧
    ∃ s b D, x = M.ordered s b ∧ M.atPair C s D ∧ M.mem b D at n
  obtain ⟨R,r⟩ := M.relate N N (M.env N)
    (fun q => WeakLabelRankEdge M (q 0) (q 1))
    (by unfold WeakLabelRankEdge EarlierWeakCandidate WeakStageKey same; sets16410)
  change M.Rel N N R (WeakLabelRankEdge M) at r
  have shape x (xn : M.mem x N) : ∃ s b, x = M.ordered s b ∧ M.mem s S ∧ M.mem b (M.app C s) := by
    obtain ⟨xp,s,b,D,rfl,cd,bd⟩ := (n _).mp xn
    exact ⟨_,_,rfl,(pair_domain cm cd).1,(map_at cm cd).symm ▸ bd⟩
  refine ⟨N,R,fun s b => ⟨?_,?_⟩,shape,r⟩
  · intro x
    obtain ⟨s',b',e,ss,bc⟩ := shape _ x
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨ss,bc⟩
  · rintro ⟨ss,bc⟩
    refine (n _).mpr ⟨(p _).mpr ⟨_,_,ss,?_,rfl⟩,_,_,_,rfl,(cm.2 _ ss).2,bc⟩
    exact (M.laws.union_spec _ _).mpr ⟨_,(cm.2 _ ss).1,bc⟩

end IU13B1.NativeProjection

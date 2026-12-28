import IU13BNativeMSGameFailureBank
import IU13BNativeMSStageWindows

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

def GlobalEarlierCandidateTests (M : ZFCModel.{0}) (I D _w z a j n g : M.obj) :=
  ∀ z' a' d t, t = M.ordered z' a' → M.mem t I →
    same M n z' z → same M n a' a → M.atPair D t d →
    ∀ k, M.mem k j ∨ k = j → TowerSubTest M d k g

theorem weak_global_cofinal_trace_impossible
    {π l r H I k J L Z A G VZ VA VG QMap Tests ST W Y N : M.obj}
    (grid : Grid M π)
    (candidates : ∀ z a, real M z → real M a → Inputs M π l r z a →
      M.mem (M.ordered z a) I)
    (jm : M.Map J M.omega M.omega) (ji : M.InjOn J M.omega)
    (lm : M.Map L M.omega M.omega) (li : M.InjOn L M.omega)
    (zm : M.Map Z M.omega VZ) (am : M.Map A M.omega VA) (gm : M.Map G M.omega VG)
    (tests : M.Map Tests I ST)
    (nodes : ∀ i, M.mem i M.omega →
      WeakCandidateStage M π H l r M.omega (M.app J i) (M.app L i) (M.app Z i) (M.app A i) ∧
      GlobalEarlierCandidateTests M I Tests M.omega (M.app Z i) (M.app A i)
        (M.app J i) (M.app L i) (M.app G i))
    (trace : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      same M (M.app L i) (M.app Z i) (M.app Z j) ∧
      same M (M.app L i) (M.app A i) (M.app A j) ∧ M.sub (M.app G i) (M.app G j))
    (bad : ∀ t, M.mem t I → FailingTests M k (M.app QMap t) W
      (M.app Tests t) (M.app Y t) (M.app N t) M.omega)
    (domain : ∀ z a, real M z → real M a → Inputs M π l r z a →
      (∀ i, M.mem i M.omega →
        same M (M.app L i) z (M.app Z i) ∧ same M (M.app L i) a (M.app A i)) →
      ∃ S VS d, M.Map S M.omega VS ∧ M.Map d (M.app QMap (M.ordered z a)) M.omega ∧
      (∀ n, M.mem n M.omega → NumberCut M (M.app QMap (M.ordered z a)) d n (M.app S n)) ∧
      ∀ i, M.mem i M.omega → M.Map (M.app G i) (M.app S (M.app J i)) k) :
    False := by
  obtain ⟨z,a,zr,ar,inp,pref⟩ := actual_visible_input_candidate_limit grid lm li zm am
    (fun i iw => (nodes _ iw).1.2.2.2.2.1)
    (fun i iw => (nodes _ iw).1.2.2.2.2.2.1)
    (fun j jw i ij => (trace _ jw _ ij).1)
    (fun j jw i ij => (trace _ jw _ ij).2.1)
    (fun i iw => (nodes _ iw).1.2.2.2.2.2.2)
  have tI := candidates _ _ zr ar inp
  have d := tests.2 _ tI
  have failed := bad _ tI
  have dMap := supportMap_iff.mp failed.1
  obtain ⟨S,_,_,sm,number,cut,stage⟩ := domain _ _ zr ar inp pref
  obtain ⟨C,_,cRead⟩ := internal_map_compose jm sm
  have legal i (iw : M.mem i M.omega) j (jj : M.mem j (M.succ (M.app J i))) :=
    (nodes _ iw).2 _ _ _ _ rfl tI (pref _ iw).1 (pref _ iw).2 d.2 _
      ((M.mem_succ _ _).mp jj)
  have stages i (iw : M.mem i M.omega) :
      M.sub (M.app C i) (M.app QMap (M.ordered z a)) ∧ M.Map (M.app G i) (M.app C i) k := by
    rw [cRead _ iw]
    exact ⟨fun t th => ((cut _ (jm.2 _ iw).1 _).mp th).1,stage _ iw⟩
  have cover a₀ (aQ : M.mem a₀ (M.app QMap (M.ordered z a))) :
      ∃ n, M.mem n M.omega ∧ ∀ i, M.mem i M.omega →
        M.mem n (M.app J i) → M.mem a₀ (M.app C i) := by
    have p := number.2 _ aQ
    exact ⟨_,p.1,fun i iw e => (cRead _ iw).symm ▸
      ((cut _ (jm.2 _ iw).1 _).mpr ⟨aQ,_,e,p.2⟩)⟩
  obtain ⟨a₀,ma,meet⟩ := legal_cofinal_chain_meets_all jm ji gm dMap legal stages
    (fun j jw i ij => (trace _ jw _ ij).2.2) cover
  apply failed.2.2
  refine ⟨a₀,supportMap_iff.mpr ma,fun j jw => ?_⟩
  obtain ⟨w,wD,sub⟩ := meet _ jw
  exact ⟨_,w,(dMap.2 _ jw).2,wD,sub⟩

end IU13B1.NativeProjection

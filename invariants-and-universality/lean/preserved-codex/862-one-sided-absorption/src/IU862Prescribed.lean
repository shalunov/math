import IU862BorelBridge
import IU862LawLift
import IU862NativeZF
import IU862GameAD

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU862.Native.Arithmetic IU862.Native.Iteration.Raw

theorem native_law (μ : M.obj) (m : BorelProbability M μ) :
    borelProbability (lawLift M (translatedFamily M) μ) ∧
    ∀ B : M.obj, DiagProb.borel B →
      ∀ v, app (lawLift M (translatedFamily M) μ) B v ↔
        v = liftCut M (IU823FO.read M μ (pull M B)) :=
  ⟨lawLift_probability m (translated_borel M) pull_borel,
    fun B b => lawLift_app μ ((translated_borel M).2 B |>.mpr b)⟩

theorem native_conull {μ E : M.obj} (m : BorelProbability M μ)
    (h : conull (lawLift M (translatedFamily M) μ) E) :
    ∃ B, M.mem B (ActualBorel M) ∧ IU823FO.read M μ B = CutOne M ∧
      ∀ r : IU823FO.Real M, M.mem r.v B → M.mem (encode r) E := by
  obtain ⟨Z,z,v,hz⟩ := lawLift_conull m (translated_borel M) pull_borel h
  have b := (actualBorel_sigma M).2.2.1 Z z
  refine ⟨_,b,?_,fun r hr => Classical.byContradiction fun e =>
    ((clopenDiff_spec _ _ _).mp hr).2 (hz r e)⟩
  have hsum := probability_complement_sum m z
  rw [v,cutAdd_comm (numerical_zero M) (m.1.2 _ b),cut_add_zero (m.1.2 _ b)] at hsum
  exact hsum

theorem encode_join (b r : IU823FO.Real M) :
    interleave (encode (IU823FO.join b r)) (encode b) (encode r) := by
  refine ⟨encode_binary _,encode_binary _,encode_binary _,fun x hx => ?_⟩
  let n : N M := ⟨x,nat_iff.mp hx⟩
  refine ⟨(plus n n).v,(S (plus n n)).v,(add_iff n n).mpr rfl,succ_iff.mpr rfl,fun v => ?_⟩
  change (app _ _ v ↔ app (encode b) n.v v) ∧ (app _ _ v ↔ app (encode r) n.v v)
  rw [graph_app (encode_graph _) _,graph_app (encode_graph b) n,graph_app (encode_graph _) _,
    graph_app (encode_graph r) n,(join_spec b r n).1,(join_spec b r n).2]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The test and the cone predicate are chosen before the Borel law. Each law
returns its own real and a full Borel set of actual native tapes. -/
theorem prescribed_diagonal (ad : AD M) (A : M.obj)
    (typed : ∀ p, M.mem p A → ∃ r d, binary r ∧ IU822Internal.degree d ∧ p = M.ordered r d) :
    ∃ H, coneTest A H ∧ ∀ μ, BorelProbability M μ →
      ∃ (c : IU823FO.Real M) (B : M.obj), M.mem B (ActualBorel M) ∧
        IU823FO.read M μ B = CutOne M ∧
        ∀ r : IU823FO.Real M, M.mem r.v B → ∀ d, IU822Internal.degree d →
          above d (encode (IU823FO.join c r)) →
          (M.mem (M.ordered (encode r) d) A ↔ M.mem (encode r) H) := by
  let _ : Nonempty M.obj := ⟨M.empty⟩
  obtain ⟨_,_,test⟩ := printed_diagonal_evaluation_8_2_2_internal_with_fair_coin
    M.obj (native_zf M) (native_internal_ad ad)
  have t : ∀ p, mem p A → ∃ r d, binary r ∧ IU822Internal.degree d ∧ orderedPair p r d := by
    intro p hp
    obtain ⟨r,d,hr,hd,e⟩ := typed p hp
    exact ⟨r,d,hr,hd,ordered_iff.mpr e⟩
  obtain ⟨H,hH,_,diag,_⟩ := test A t
  refine ⟨H,hH,fun μ m => ?_⟩
  obtain ⟨c,E,hc,hE,w⟩ := diag _ (native_law μ m).1
  obtain ⟨b,rfl⟩ := binary_iff.mp hc
  obtain ⟨B,hB,v,g⟩ := native_conull m hE
  refine ⟨b,B,hB,v,fun r hr d hd hi => ?_⟩
  exact app_iff.symm.trans (w _ _ (g r hr) hd ⟨_,encode_join b r,hi⟩)

end IU862.Native.Bridge
end

import IU13BNativeMSOriginalStreamProject
import IU13BNativeMSGlobalLegalPositive

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_original_prefix_tests_make_legal_stage
    {κ I D F Keys V W H n j z a Y N C f y μ c VC : M.obj}
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ) (jw : M.mem j M.omega)
    (hm : M.Map H M.omega M.omega) (fm : M.Map F I V)
    (fread : ∀ t, M.mem t I → M.Map (M.app F t) M.omega Keys)
    (words : ∀ z a k, M.mem (M.ordered z a) I → M.mem k M.omega →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧ M.app (M.app F (M.ordered z a)) k = M.ordered k u)
    (dMap : ∀ t d, M.mem t I → M.atPair D t d → M.Map d M.omega W)
    (windows : AllEarlierWindows M H j n)
    (localMap : M.Map f M.omega Keys) (cm : M.Map c M.omega VC)
    (localRead : ∀ j, M.mem j M.omega → ∃ u, ExactBitPrefix M (M.app H j) a u ∧
      M.app f j = M.ordered j u ∧ M.app y j = M.app Y (M.ordered j u) ∧
      M.app μ j = M.app N (M.ordered j u) ∧ M.app c j = M.app C (M.ordered j u))
    (global : ∀ s, M.mem s Keys → M.mem (M.app C s) (M.app N s) ∧
      M.sub (M.app C s) (M.app Y s) ∧ GlobalTestMeet M F D I M.omega s (M.app C s))
    (filter : ∀ s, M.mem s Keys → PowerFilter M (M.app Y s) (M.app N s))
    (complete : ∀ s, M.mem s Keys → CompleteOn M κ (M.app N s))
    (scope : ∀ s A, M.mem s Keys → M.mem A (M.app N s) → M.sub A (M.app Y s))
    (proj : ∀ b j, M.mem b M.omega → M.mem j M.omega → M.sub b j →
      ∃ p, M.Map p (M.app y j) (M.app y b) ∧
        (∀ v, M.mem v (M.app y j) → M.sub (M.app p v) v) ∧
        MeasuresBy M (M.app y j) (M.app y b) (M.app μ j) (M.app μ b) p) :
    ∃ K, M.mem K (M.app μ j) ∧ ∀ b, M.mem b K ↔ M.mem b (M.app y j) ∧
      GlobalEarlierCandidateTests M I D M.omega z a j n b := by
  obtain ⟨u,_,fu,yu,nu,_⟩ := localRead j jw
  have key : M.mem (M.ordered j u) Keys := fu ▸ (localMap.2 _ jw).1
  have pre k (p : M.mem k j ∨ k = j) : M.mem k M.omega :=
    p.elim (fun x => M.omega_ord.1 _ jw _ x) (fun e => e.symm ▸ jw)
  apply actual_global_legal_stage_measure_one ok wk jw hm fm fread words cm dMap windows
  · intro k p
    obtain ⟨v,vs,vf,_,_,vc⟩ := localRead k (pre k p)
    exact ⟨v,vs,vc.symm ▸ (global _ (vf ▸ (localMap.2 _ (pre k p)).1)).2.2⟩
  · exact yu.symm ▸ nu.symm ▸ filter _ key
  · exact nu.symm ▸ complete _ key
  · intro A h
    exact yu.symm ▸ scope _ A key (nu ▸ h)
  · intro k kw
    obtain ⟨v,_,fv,yv,nv,cv⟩ := localRead k kw
    rw [cv,nv,yv]
    exact ⟨(global _ (fv ▸ (localMap.2 _ kw).1)).1,
      (global _ (fv ▸ (localMap.2 _ kw).1)).2.1⟩
  · intro k ks
    have a := (M.mem_succ _ _).mp ks
    exact proj _ _ (pre _ a) jw
      (by
        intro t tm
        rcases a with lt | rfl
        · exact ((M.omega_ord.2.1 _ jw) _ lt) _ tm
        · exact tm)

end IU13B1.NativeProjection

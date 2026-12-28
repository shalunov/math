import IU13BNativeMSCurriedOriginalRows

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_single_real_original_prefix_stream
    {K H a Y N C VY VN VC : M.obj}
    (keys : M.Product M.omega (M.power M.omega) K)
    (hm : M.Map H M.omega M.omega)
    (ym : M.Map Y K VY) (nm : M.Map N K VN) (cm : M.Map C K VC) :
    ∃ f y n c, M.Map f M.omega K ∧ M.Map y M.omega VY ∧ M.Map n M.omega VN ∧
      M.Map c M.omega VC ∧
      ∀ j, M.mem j M.omega → ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        M.app f j = M.ordered j u ∧ M.app y j = M.app Y (M.ordered j u) ∧
        M.app n j = M.app N (M.ordered j u) ∧ M.app c j = M.app C (M.ordered j u) := by
  let b := M.ordered M.empty a
  let I := M.singleton b
  have ib : M.mem b I := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have shape x (h : M.mem x I) : ∃ z a', x = M.ordered z a' :=
    ⟨M.empty,a,((M.laws.pair_spec _ _ _).mp h).elim id id⟩
  obtain ⟨P,prod⟩ := M.cartesian I M.omega
  obtain ⟨JF,CF,VF,VG,FY,FN,fm,_,_,cf,yf,nf,link,visible⟩ :=
    actual_curry_same_original_rows prod keys hm shape ym nm
  obtain ⟨c,cc,cRead⟩ := internal_map_compose (cf _ ib) cm
  refine ⟨M.app CF b,M.app FY b,M.app FN b,c,cf _ ib,yf _ ib,nf _ ib,cc,?_⟩
  intro j jw
  obtain ⟨u,p,e⟩ := visible M.empty a j ib jw
  exact ⟨u,p,e,(link _ _ ib jw).1.trans (congrArg (M.app Y) e),
    (link _ _ ib jw).2.trans (congrArg (M.app N) e),(cRead _ jw).trans (congrArg (M.app C) e)⟩

end IU13B1.NativeProjection

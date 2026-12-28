import IU13BNativeMSFullCandidateFamily

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def ExactBitPrefix (M : ZFCModel.{0}) (m a u : M.obj) :=
  ∀ b, M.mem b u ↔ M.mem b m ∧ M.mem b a

def CandidatePrefixKey (M : ZFCModel.{0}) (H x out : M.obj) :=
  ∃ y j z a m u, x = M.ordered y j ∧ y = M.ordered z a ∧
    M.atPair H j m ∧ ExactBitPrefix M m a u ∧ out = M.ordered j u

theorem actual_candidate_prefix_key_map {I P K H : M.obj}
    (prod : M.Product I M.omega P) (keys : M.Product M.omega (M.power M.omega) K)
    (hm : M.Map H M.omega M.omega)
    (Ishape : ∀ x, M.mem x I → ∃ z a, x = M.ordered z a) :
    ∃ F, M.Map F P K ∧ ∀ z a j,
      M.mem (M.ordered z a) I → M.mem j M.omega →
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        M.app F (M.ordered (M.ordered z a) j) = M.ordered j u := by
  obtain ⟨R,r⟩ := M.relate P K (M.env H)
    (fun s => CandidatePrefixKey M (s 2) (s 0) (s 1))
    (by unfold CandidatePrefixKey ExactBitPrefix; sets16410)
  change M.Rel P K R (CandidatePrefixKey M H) at r
  obtain ⟨F,fm,read⟩ := select r (by
    intro x xp
    obtain ⟨y,j,yi,jw,rfl⟩ := (prod _).mp xp
    obtain ⟨z,a,rfl⟩ := Ishape _ yi
    obtain ⟨u,h⟩ := M.cut (M.app H j) (M.env a)
      (fun s => M.mem (s 0) (s 1)) (by sets16410)
    change ExactBitPrefix M (M.app H j) a u at h
    have ur : real M u := (M.laws.power_spec _ _).mpr
      (fun b bu => M.omega_ord.1 _ (hm.2 _ jw).1 _ ((h _).mp bu).1)
    exact ⟨_,(keys _).mpr ⟨_,_,jw,ur,rfl⟩,_,_,_,_,_,_,rfl,rfl,(hm.2 _ jw).2,h,rfl⟩)
  refine ⟨F,fm,fun z a j yi jw => ?_⟩
  obtain ⟨x,l,z',a',m,u,e,f,hm',h,p⟩ := read _ ((prod _).mpr ⟨_,_,yi,jw,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
  exact ⟨u,(map_at hm hm').symm ▸ h,p⟩

end IU13B1.NativeProjection

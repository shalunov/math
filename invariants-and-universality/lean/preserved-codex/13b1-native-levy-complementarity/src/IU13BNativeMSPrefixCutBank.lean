import IU13BNativeMSPrefixDef
import IU13BNativeMSCanonicalPack

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
variable {M : ZFCModel.{0}}

def ExactRawCut (M : ZFCModel.{0}) (F π i q T d w one zero u j A : M.obj) :=
  ∀ a, M.mem a A ↔ DefMSPassing M F π i q T u w one zero a ∧
    ∃ n, M.mem n j ∧ M.atPair d a n

def ExactRawOrder (M : ZFCModel.{0}) (w A B : M.obj) :=
  ∀ z, M.mem z B ↔ ∃ a b, M.mem a A ∧ M.mem b A ∧
    z = M.ordered a b ∧ DefKB M w a b

theorem actual_old_prefix_cut_bank (M : ZFCModel.{0}) (F π i q T d I : M.obj)
    (prod : M.Product M.omega (M.power M.omega) I) :
    ∃ A B Z, M.Map A I (M.power F) ∧ M.Map B I (M.power Z) ∧
      ∀ j u, M.mem j M.omega → real M u →
        ExactRawCut M F π i q T d M.omega M.one M.empty u j (M.app A (M.ordered j u)) ∧
        ExactRawOrder M M.omega (M.app A (M.ordered j u)) (M.app B (M.ordered j u)) := by
  obtain ⟨Z,z⟩ := M.cartesian F F
  obtain ⟨R,r⟩ := M.relate I (M.power F)
    (push F (push π (push i (push q (push T (push d (push M.omega (push M.one (M.env M.empty)))))))))
    (fun s => ∃ j u, s 0 = M.ordered j u ∧
      ExactRawCut M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) u j (s 1))
    (by unfold ExactRawCut DefMSPassing DefMSPartial SupportMap ObservedGuard Address PairAt; sets16410)
  change M.Rel I (M.power F) R (fun s A => ∃ j u, s = M.ordered j u ∧
    ExactRawCut M F π i q T d M.omega M.one M.empty u j A) at r
  obtain ⟨A,am,ar⟩ := select r (by
    intro s ss
    obtain ⟨j,u,jw,ur,rfl⟩ := (prod _).mp ss
    obtain ⟨A,h⟩ := M.cut F
      (push F (push π (push i (push q (push T (push d (push M.omega (push M.one
        (push M.empty (push u (M.env j)))))))))))
      (fun s => DefMSPassing M (s 1) (s 2) (s 3) (s 4) (s 5) (s 10)
        (s 7) (s 8) (s 9) (s 0) ∧ ∃ n, M.mem n (s 11) ∧ M.atPair (s 6) (s 0) n)
      (by unfold DefMSPassing DefMSPartial SupportMap ObservedGuard Address PairAt; sets16410)
    change ∀ a, M.mem a A ↔ M.mem a F ∧
      DefMSPassing M F π i q T u M.omega M.one M.empty a ∧ ∃ n, M.mem n j ∧ M.atPair d a n at h
    refine ⟨A,(M.laws.power_spec _ _).mpr (fun a aa => ((h a).mp aa).1),_,_,rfl,fun a => ?_⟩
    exact (h a).trans ⟨fun a => a.2,fun a => ⟨a.1.1,a⟩⟩)
  obtain ⟨Q,t⟩ := M.relate I (M.power Z) (push A (M.env M.omega))
    (fun s => ∃ C, M.atPair (s 2) (s 0) C ∧ ExactRawOrder M (s 3) C (s 1))
    (by unfold ExactRawOrder DefKB DefWordAgree SupportMap; sets16410)
  change M.Rel I (M.power Z) Q (fun s B => ∃ C,
    M.atPair A s C ∧ ExactRawOrder M M.omega C B) at t
  obtain ⟨B,bm,br⟩ := select t (by
    intro s ss
    obtain ⟨C,h⟩ := M.cut Z (push (M.app A s) (M.env M.omega))
      (fun q => ∃ a b, M.mem a (q 1) ∧ M.mem b (q 1) ∧ q 0 = M.ordered a b ∧ DefKB M (q 2) a b)
      (by unfold DefKB DefWordAgree SupportMap; sets16410)
    change ∀ t, M.mem t C ↔ M.mem t Z ∧ ∃ a b,
      M.mem a (M.app A s) ∧ M.mem b (M.app A s) ∧ t = M.ordered a b ∧ DefKB M M.omega a b at h
    refine ⟨C,(M.laws.power_spec _ _).mpr (fun c cc => ((h c).mp cc).1),_,(am.2 _ ss).2,fun c => ?_⟩
    have hA := (M.laws.power_spec _ _).mp (am.2 _ ss).1
    exact (h c).trans ⟨fun q => q.2,fun ⟨a,b,aa,ba,e,k⟩ =>
      ⟨(z _).mpr ⟨_,_,hA _ aa,hA _ ba,e⟩,a,b,aa,ba,e,k⟩⟩)
  refine ⟨A,B,Z,am,bm,fun j u jw ur => ?_⟩
  have J := (prod _).mpr ⟨_,_,jw,ur,rfl⟩
  obtain ⟨k,v,e,cut⟩ := ar _ J
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨C,ac,ord⟩ := br _ J
  exact ⟨cut,(map_at am ac).symm ▸ ord⟩

end IU13B1.NativeProjection

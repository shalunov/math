import IU13BNativeMSLegalFactorRank
import IU13BNativeMSPackedRankBranches
import IU13BNativeMSPackedOrdinalBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def PackedFunctionRank (M : ZFCModel.{0}) (P f b : M.obj) :=
  ∃ D T L q, q = M.ordered T L ∧ P = M.ordered D q ∧ M.atPair L f b

theorem packed_function_rank_is_unique {P f a b B U θ : M.obj}
    (pack : NativeOrdinalPowerPack M B U θ P)
    (x : PackedFunctionRank M P f a) (y : PackedFunctionRank M P f b) : a = b := by
  obtain ⟨D,T,L,q,rfl,e,p⟩ := pack
  obtain ⟨D₁,T₁,L₁,q₁,rfl,e₁,h⟩ := x
  obtain ⟨D₂,T₂,L₂,q₂,rfl,e₂,k⟩ := y
  obtain ⟨rfl,h₁⟩ := ordered_inj (M := M) (e.symm.trans e₁)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h₁
  obtain ⟨rfl,h₂⟩ := ordered_inj (M := M) (e.symm.trans e₂)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h₂
  have m := p.2.2.1
  exact (map_at m h).symm.trans (map_at m k)

theorem actual_legal_ordinal_values {S B U H F VJ VF Ω θ : M.obj}
    (hm : M.Map H S VJ) (fm : M.Map F S VF)
    (pack : ∀ s, M.mem s S → NativeOrdinalPowerPack M (M.app B s) (M.app U s) θ (M.app H s))
    (fmap : ∀ s, M.mem s S → M.Map (M.app F s) (M.app B s) θ)
    (scope : ∀ s D T L, M.mem s S →
      NativeOrdinalPowerRecord M (M.app B s) (M.app U s) θ D T L → M.sub T Ω) :
    ∃ G, M.Map G S Ω ∧ ∀ s, M.mem s S →
      PackedFunctionRank M (M.app H s) (M.app F s) (M.app G s) := by
  obtain ⟨R,r⟩ := M.relate S Ω (push H (M.env F))
    (fun q => ∃ p f, M.atPair (q 2) (q 0) p ∧ M.atPair (q 3) (q 0) f ∧
      PackedFunctionRank M p f (q 1))
    (by unfold PackedFunctionRank; sets16410)
  change M.Rel S Ω R (fun s a => ∃ p f, M.atPair H s p ∧ M.atPair F s f ∧
    PackedFunctionRank M p f a) at r
  obtain ⟨G,gm,read⟩ := select r (by
    intro s ss
    obtain ⟨D,T,L,q,e,p,rec⟩ := pack _ ss
    have exactRec := rec
    have memD := (exactRec.1 _).mpr (fmap _ ss)
    have h := exactRec.2.2.1.2 _ memD
    exact ⟨_,scope _ _ _ _ ss rec _ h.1,_,_,(hm.2 _ ss).2,(fm.2 _ ss).2,_,_,_,_,e,p,h.2⟩)
  refine ⟨G,gm,fun s ss => ?_⟩
  obtain ⟨p,f,hp,hf,read⟩ := read _ ss
  exact (map_at hm hp).symm ▸ (map_at fm hf).symm ▸ read

end IU13B1.NativeProjection

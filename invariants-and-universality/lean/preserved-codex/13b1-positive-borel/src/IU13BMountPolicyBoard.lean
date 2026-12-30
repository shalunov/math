import IU13BMountPolicyTags
import IU13BMountPolicyRegions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

def Edge (M : ZFCModel.{0}) (a b c A E raw x y : M.obj) : Prop :=
  (∃ h m k, x = M.ordered a h ∧ k = M.ordered h m ∧ y = M.ordered b k ∧ M.atPair A h m) ∨
  (∃ k z, x = M.ordered b k ∧ y = M.ordered c z ∧ M.atPair E k z) ∨
    ∃ z i u h, x = M.ordered c z ∧ u = M.ordered z i ∧ y = M.ordered a h ∧ M.atPair raw u h

def Turn (M : ZFCModel.{0}) (a c Clock Length x : M.obj) :=
  (∃ h, x = M.ordered a h) ∨
    ∃ h p z n k l, x = M.ordered c z ∧ z = M.ordered h p ∧ M.atPair Length h n ∧
      M.atPair Clock k l ∧ (∀ i, M.mem i n ↔ M.mem i l ∨ i = l)

structure Board (M : ZFCModel.{0}) (H I Z Clock Length A E raw P T J : M.obj) : Prop where
  pos : ∀ x, M.mem x P ↔ Posted M H I Z x
  edges : M.Rel P P J (Edge M M.empty M.one M.two A E raw)
  turn : ∀ x, M.mem x T ↔ M.mem x P ∧ Turn M M.empty M.two Clock Length x

theorem board (M : ZFCModel.{0}) (H I Z Clock Length A E raw : M.obj) :
    ∃ P T J, Board M H I Z Clock Length A E raw P T J := by
  obtain ⟨P,p⟩ := positions M H I Z
  obtain ⟨J,j⟩ := M.relate P P (push M.empty (push M.one (push M.two (push A (push E (M.env raw))))))
    (fun q => Edge M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 0) (q 1))
    (by unfold Edge; sets16410)
  obtain ⟨T,t⟩ := M.cut P (push M.empty (push M.two (push Clock (M.env Length))))
    (fun q => Turn M (q 1) (q 2) (q 3) (q 4) (q 0)) (by unfold Turn; sets16410)
  exact ⟨P,T,J,p,j,t⟩

end Policies
end Arena
end IU13B1.Neeman

import IU13BMountPolicyOffer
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

def Posted (M : ZFCModel.{0}) (H I Z x : M.obj) :=
  (∃ h, M.mem h H ∧ x = M.ordered M.empty h) ∨
  (∃ i, M.mem i I ∧ x = M.ordered M.one i) ∨
  ∃ z, M.mem z Z ∧ x = M.ordered M.two z

theorem joined (M : ZFCModel.{0}) (a b : M.obj) :
    ∃ c, ∀ x, M.mem x c ↔ M.mem x a ∨ M.mem x b := by
  refine ⟨M.sUnion (M.pair a b),?_⟩
  intro x
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨y,v,h⟩
    rcases (M.laws.pair_spec _ _ _).mp v with rfl|rfl
    · exact .inl h
    · exact .inr h
  rintro (h|h)
  · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
  exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩

theorem one_tag (M : ZFCModel.{0}) (a A : M.obj) :
    ∃ c, ∀ x, M.mem x c ↔ ∃ v, M.mem v A ∧ x = M.ordered a v := by
  obtain ⟨c,p⟩ := M.cartesian (M.singleton a) A
  refine ⟨c,fun x => (p _).trans ?_⟩
  constructor
  · rintro ⟨i,v,q,vA,eq⟩
    have h : i = a := ((M.laws.pair_spec _ _ _).mp q).elim id id
    exact ⟨_,vA,h ▸ eq⟩
  rintro ⟨v,va,eq⟩
  exact ⟨_,_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),va,eq⟩

theorem positions (M : ZFCModel.{0}) (H I Z : M.obj) :
    ∃ P, ∀ x, M.mem x P ↔ Posted M H I Z x := by
  obtain ⟨A,a⟩ := one_tag M M.empty H
  obtain ⟨B,b'⟩ := one_tag M M.one I
  obtain ⟨C,c⟩ := one_tag M M.two Z
  obtain ⟨U,u⟩ := joined M B C
  obtain ⟨P,p⟩ := joined M A U
  exact ⟨P,fun x => (p x).trans (or_congr (a x) ((u x).trans (or_congr (b' x) (c x))))⟩

theorem tags (M : ZFCModel.{0}) :
    M.empty ≠ M.one ∧ M.empty ≠ M.two ∧ M.one ≠ M.two := by
  have sep {x y : M.obj} (h : M.mem x y) : x ≠ y := fun e => not_self M _ (e ▸ h)
  exact ⟨sep (at_top _ _),sep (below_top (at_top _ _)),sep (at_top _ _)⟩

end Policies
end Arena
end IU13B1.Neeman

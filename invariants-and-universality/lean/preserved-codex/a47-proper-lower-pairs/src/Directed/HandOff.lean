import Directed.MaskedSlice
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

open Design
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M}

/-- An obstruction independent of the ordinary maps, or the upper
estimates on a cone using the one concrete directed design. The
general observation field still has its original availability input. -/
theorem ordinary_or_masks {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (law : imageLaw K P) :
    OnCone (M:=M) Labels.MaskFailure ∨
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ ∀ Q A₀, ∃ C,
        TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
        (∀ B, TLe C B → (design M).PrefixLaw J P C B) ∧
        (∀ X, TLe C X → StableLabel J X) ∧
        (∀ B, TLe C B → (design M).UpperLaw J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q) ∧
        ∀ F μ w₀, Coded F → (∀ x y, degree x = degree y → Same (F x) (F y)) →
          Sampler μ → Inside w₀ → ∀ B, TLe C B →
          (∀ X, TLe B X → StableAt F X) → Available J F μ w₀ P B →
          (design M).UpperLaw J F μ w₀ P C B Q := by
  obtain ⟨J,g,k,h,y,z⟩ := ordinary_actual ad field l v law
  apply or_iff_not_imp_left.mpr
  intro m
  refine ⟨J,g,k,h,y,fun Q A₀ => ?_⟩
  obtain ⟨C,a,b,u,d,r⟩ := z Q A₀
  exact ⟨C,a,b,u,d,r.resolve_right fun bad =>
    m (Labels.high_masks ad g (h.translated g) ⟨C,bad⟩)⟩

end Product

end Directed

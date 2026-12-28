import IU13BSparseLift

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

variable {O : IU11121.Forcing.Order M.toSets} (B₀ : Presentation O)
  {Z : Set M.obj}

theorem lift_ask (g : Generic O Z) (h : Generic P G)
    (w : Visible (checkInclusion B₀ g) (g.name F) G)
    (yes : Bool) (r K f U b x y : M.obj) :
    Ask L h yes r K f U b x y ↔
      Ask B₀ g yes (translated B₀ F r) (translated B₀ F K) (translated B₀ F f)
      (translated B₀ F U) (translated B₀ F b) x y := by
  obtain ⟨j,a,l,_⟩ := embed_extension L h w
  rw [translated_iff B₀ g]
  unfold Ask Evaluated
  dsimp only
  rw [←a,←a,←a,←a,←a,←l,←l]
  exact and_congr (j.mem _ _).symm (and_congr (j.graph _ _ _).symm
    (sign_congr yes (j.graph _ _ _).symm))

theorem can_equiv [Countable M.obj] (w : Represents B₀ C R F)
    (i : ∀ {Z}, Generic O Z → Generic P (Pull M C R Z))
    (s : ∀ {G}, Generic P G → ∃ Z, Generic O Z ∧ Pull M C R Z = G)
    (yes : Bool) (r K f U b x y : M.obj) :
    Can M yes L.carrier L.edges r K f U b x y ↔
    Can M yes B₀.carrier B₀.edges (translated B₀ F r) (translated B₀ F K)
      (translated B₀ F f) (translated B₀ F U) (translated B₀ F b) x y := by
  rw [can_iff L,can_iff B₀]
  constructor
  · rintro ⟨G,h,d⟩
    obtain ⟨Z,g,rfl⟩ := s h
    exact ⟨Z,g,(lift_ask L B₀ g h (w g) _ _ _ _ _ _ _ _).mp d⟩
  rintro ⟨Z,g,d⟩
  exact ⟨_,i g,(lift_ask L B₀ g (i g) (w g) _ _ _ _ _ _ _ _).mpr d⟩

end IU13B1.Sparse

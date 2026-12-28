import IU13BSparseTranslated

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

theorem Decoded.ask (h : Decoded M yes θ w x y T C E r K f U b t)
    (g : Generic P G) (v : Represents L C R F)
    (l : Induced M T C E (Pull M C R G)) (m : t ∈ Pull M C R G) :
    Ask L g yes (translated L F r) (translated L F K) (translated L F f)
      (translated L F U) (translated L F b) x y := by
  unfold Ask
  simp only [name_translated L g]
  exact h.value l (v g) m

theorem translated_iff (g : Generic P G) (F : M.obj) (yes : Bool) (r K f U b x y : M.obj) :
    Ask L g yes (translated L F r) (translated L F K) (translated L F f)
      (translated L F U) (translated L F b) x y ↔
      Evaluated (checkInclusion L g) (g.name F) yes r K f U b x y := by
  unfold Ask
  simp only [name_translated L g]
  rfl

theorem Decoded.can [Countable M.obj] (h : Decoded M yes θ w x y T C E r K f U b t)
    (v : Represents L C R F) (a : M.mem p L.carrier)
    (i : ∀ {G}, Generic P G → p ∈ G →
      Induced M T C E (Pull M C R G) ∧ t ∈ Pull M C R G) :
    Can M yes L.carrier L.edges (translated L F r) (translated L F K)
      (translated L F f) (translated L F U) (translated L F b) x y := by
  obtain ⟨_,g,b₀⟩ := generate P ((L.valid _).mp a)
  exact (can_iff L _ _ _ _ _ _ _ _).mpr ⟨_,g,h.ask L g v (i g b₀).1 (i g b₀).2⟩

end IU13B1.Sparse

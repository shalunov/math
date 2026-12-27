import Consequences224
import IU222Printed

open IU16410 IU823FO
open IU222FO (CountableIn FiniteIn diff)
open IU224 (Action Preserves Layout UF Maps orbits push tensor)
namespace Joined224
universe u
set_option autoImplicit false

/-- The original physical statement, for any two internal site layouts. -/
theorem physical_matching_of_ad
    (M : Model.{u}) (ad : AD M) {I G a J H b T V : M.obj}
    (ci : CountableIn M I) (cj : CountableIn M J) (v : UF M T V)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (tgt : Action M J H) (pt : Preserves M J H b) (co : CompactOn M J H)
    {e d : M.obj} (li : Layout M I e) (lj : Layout M J d) :
    IU224.RK M I G a e J H b d T V ↔ Matching M I G a J H b T V :=
  physical_matching_iff ad (IU222FO.support_of_ad M ad).2.1
    ci cj v ha hb src ps tgt pt co li lj

/-- The same equivalence for the two orbit laws, with V outermost. -/
theorem matching_of_ad
    (M : Model.{u}) (ad : AD M) {I G a J H b T V : M.obj}
    (ci : CountableIn M I) (cj : CountableIn M J) (v : UF M T V)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (tgt : Action M J H) (pt : Preserves M J H b) (co : CompactOn M J H) :
    OrbitRK M I G a J H b T V ↔ Matching M I G a J H b T V := by
  obtain ⟨_,li⟩ := layout_exists ci
  obtain ⟨_,lj⟩ := layout_exists cj
  exact (orbit_iff ad ci cj li lj).trans
    (physical_matching_of_ad M ad ci cj v ha hb src ps tgt pt co li lj)

/-- Least-Supports, ls:thm:rmatching. The permutation for each g fixes the
    complement of K. The old entries use the restricted pointwise fixer of K. -/
theorem printed_matching_2_2_4
    (M : Model.{u}) (ad : AD M) {I G a J H b T V : M.obj}
    (ci : CountableIn M I) (cj : CountableIn M J) (v : UF M T V)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (tgt : Action M J H) (pt : Preserves M J H b) (co : CompactOn M J H) :
    (∃ f, Maps M (IU224.Cross M T (orbits M I G)) (orbits M J H) f ∧
      push M (IU224.Cross M T (orbits M I G)) (orbits M J H) f
        (tensor M T V (orbits M I G) (law M I G a)) = law M J H b) ↔
    ∃ U K δ, M.sub U I ∧ M.sub K J ∧
      (∀ g, M.mem g G → ∀ i, M.mem i I → (M.mem i U ↔ M.mem (read M g i) U)) ∧
      Maps M U K δ ∧
      (∀ j, M.mem j K → (∃ i, M.mem i U ∧ read M δ i = j) ∧
        ∃ F, FiniteIn M F ∧ ∀ i, M.mem i F ↔ M.mem i U ∧ read M δ i = j) ∧
      (∀ i, M.mem i U → TLe (IU222FO.row M a i) (IU222FO.row M b (read M δ i))) ∧
      (∀ g, M.mem g G → ∃ h, M.mem h H ∧ (∀ j, M.mem j (diff M J K) → read M h j = j) ∧
        ∀ i, M.mem i U → read M δ (read M g i) = read M h (read M δ i)) ∧
      (let L := diff M J K
       let Q := IU224.onSet M (IU224.space M L L) fun q =>
         ∃ h, M.mem h H ∧ (∀ j, M.mem j K → read M h j = j) ∧ IU224.restrict M L h = q
       ∃ t, Maps M T (orbits M L Q) t ∧
         push M T (orbits M L Q) t V = law M L Q (IU224.restrict M L b)) := by
  have h := matching_of_ad M ad ci cj v ha hb src ps tgt pt co
  constructor
  · rintro ⟨f,hf,eq⟩
    obtain ⟨U,K,δ,⟨sub,k,map,fin,inv,equiv⟩,le,old⟩ :=
      h.mp ⟨f,(IU224.maps_iff _ _ _).mpr hf,eq⟩
    refine ⟨U,K,δ,sub,k,inv,map,fin,le,equiv,?_⟩
    simpa only [Residual,induced,Pointwise,mask_twice k] using old
  rintro ⟨U,K,δ,sub,k,inv,map,fin,le,equiv,old⟩
  have r : Residual M J H b K T V := by
    simpa only [Residual,induced,Pointwise,mask_twice k] using old
  obtain ⟨f,hf,eq⟩ := h.mpr ⟨U,K,δ,⟨sub,k,map,fin,inv,equiv⟩,le,r⟩
  exact ⟨f,(IU224.maps_iff _ _ _).mp hf,eq⟩

end Joined224

import IU224Printed
import IU874Compact

open IU16410 IU823FO
open IU222FO (FiniteIn diff)
open IU224 (Action Preserves UF Maps orbits push tensor)
open Joined224 (law)
namespace IU874Finite
universe u
set_option autoImplicit false

/-- InvariantChoice.tex, inv:t:perm, Theorem 8.7.4.
    Both groups are finite by finite_action. The two pointwise stabilizers have
    opposite fixed sets. V is the outer ultrafilter, including for empty lists. -/
theorem printed_matching_8_7_4
    (M : Model.{u}) (ad : AD M) {I G a J H b T V : M.obj}
    (fi : FiniteIn M I) (fj : FiniteIn M J) (v : UF M T V)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (tgt : Action M J H) (pt : Preserves M J H b) :
    (∃ f, Maps M (IU224.Cross M T (orbits M I G)) (orbits M J H) f ∧
      push M (IU224.Cross M T (orbits M I G)) (orbits M J H) f
        (tensor M T V (orbits M I G) (law M I G a)) = law M J H b) ↔
    ∃ U K δ, M.sub U I ∧ M.sub K J ∧
      (∀ g, M.mem g G → ∀ i, M.mem i I → (M.mem i U ↔ M.mem (read M g i) U)) ∧
      Maps M U K δ ∧
      (∀ j, M.mem j K → ∃ i, M.mem i U ∧ read M δ i = j) ∧
      (∀ i, M.mem i U → TLe (IU222FO.row M a i) (IU222FO.row M b (read M δ i))) ∧
      (∀ g, M.mem g G → ∃ h, M.mem h H ∧ (∀ j, M.mem j (diff M J K) → read M h j = j) ∧
        ∀ i, M.mem i U → read M δ (read M g i) = read M h (read M δ i)) ∧
      (let L := diff M J K
       let Q := IU224.onSet M (IU224.space M L L) fun q =>
         ∃ h, M.mem h H ∧ (∀ j, M.mem j K → read M h j = j) ∧ IU224.restrict M L h = q
       ∃ t, Maps M T (orbits M L Q) t ∧
         push M T (orbits M L Q) t V = law M L Q (IU224.restrict M L b)) := by
  have matching := Joined224.printed_matching_2_2_4 M ad
    (IU222FO.finite_countable fi) (IU222FO.finite_countable fj) v
    ha hb src ps tgt pt (compact_of_finite_positions fj tgt)
  constructor
  · intro reduction
    obtain ⟨U,K,δ,ui,kj,inv,map,fibers,le,equiv,old⟩ := matching.mp reduction
    exact ⟨U,K,δ,ui,kj,inv,map,fun j hj => (fibers j hj).1,le,equiv,old⟩
  · rintro ⟨U,K,δ,ui,kj,inv,map,onto,le,equiv,old⟩
    exact matching.mpr ⟨U,K,δ,ui,kj,inv,map,
      fun j hj => ⟨onto j hj,finite_fiber fi ui δ j⟩,le,equiv,old⟩

end IU874Finite

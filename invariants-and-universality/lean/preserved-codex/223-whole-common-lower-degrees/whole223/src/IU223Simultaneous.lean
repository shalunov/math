import IU223Anchored
import IU223DrawCopies

open IU16410 IU222FO IU223FO.Slice IU223FO.Project
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}} {I J a H S₀ U : M.obj}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

/-- On this family the computed sites are exactly the essential sites.
This identifies the actual masks, including their internal array codes. -/
theorem common_lower_domain (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Factors M I J a H S₀ ∧ Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Computed M I J a H S₀ S₀ ∧
      (∀ j, M.mem j J → ∃ g, IU222FO.Lists M g (fun x => C M I a (read M H j) (degree x))) ∧
      Typical M I (fun r => Domain M I J a H S₀ S₀ r ∧
        (∀ U, M.sub U J → (∃ j, M.mem j U) →
          (Overlap M S₀ U ↔ Common M I a H U r)) ∧
        (∀ j, M.mem j J → ∀ i, M.mem i (read M S₀ j) →
          Lower M (degree (X M a r i)) (Output M I a (read M H j) r) ∧
          ¬C M I a (read M H j) (degree (X M a r i))) ∧
        (∀ i, M.mem i I → ∀ k, M.mem k I → i ≠ k →
          ¬TLe (X M a r k) (X M a r i) ∧ ¬TLe (X M a r i) (X M a r k) ∧
          read M (draw M I a r) i ≠ read M (draw M I a r) k)) ∧
      IU223FO.Path.Conclusion M I J a H S₀ := by
  obtain ⟨S,K,m,e,l,k,b,u,_,_,_,t⟩ := common_lower_progress ad c q a f
  have z := t.resolve_right (by
    rintro ⟨j,i,v,_,p⟩
    exact p.2.2.1 (Fixed.essential_hit ad c (f _ v) p.1 p.2.1))
  obtain ⟨rfl,s,h⟩ := z
  refine ⟨K,m,s,e,l,k,b,?_,h⟩
  apply (typical_pair u (all_draws_incomparable ad c a)).imp
  intro r _ v
  have w := v.1.1
  refine ⟨w,fun U sub ne => ?_,?_,v.2⟩
  · obtain ⟨left,right⟩ := bounds w sub ne
    exact ⟨left,right⟩
  intro j hj i hi
  obtain ⟨x,y⟩ := (w.2.2.1 j hj i).mp hi
  exact ⟨(lower_degree _ _).mpr y,fun b => (w.1 j hj).2.1 i x ((C_degree _).mp b)⟩

/-- Compare actual laws without assuming any given support array on
either presentation. Both arrays are supplied on their own input sets. -/
theorem law_determines_common_lower (ad : AD M) {I' b H' : M.obj}
    (c : CountableIn M I) (c' : CountableIn M I') (q : CountableIn M J)
    (f : Family M I J H) (g : Family M I' J H')
    (h : law M I J a H = law M I' J b H') :
    ∃ S T, Supports M I J a H S ∧ Supports M I' J b H' T ∧
      (∀ j, M.mem j J → ∀ d, C M I a (read M H j) d ↔ C M I' b (read M H' j) d) ∧
      ∀ U, M.sub U J → (∃ j, M.mem j U) →
        (Overlap M S U ↔ Overlap M T U) ∧
        (Typical M I (Common M I a H U) ↔ Typical M I' (Common M I' b H' U)) := by
  obtain ⟨S,s,_,_,_,intr,_⟩ := Fixed.from_actual_slices ad (IU222FO.support_of_ad M ad).1 c q a f
  obtain ⟨T,t,_⟩ := Fixed.from_actual_slices ad (IU222FO.support_of_ad M ad).1 c' q b g
  refine ⟨S,T,s,t,fun _ hj d => equal_constants f g h hj d,?_⟩
  intro U sub ne
  exact ⟨intr _ _ _ _ c' g t h U sub ne,common_tests f g h sub⟩

/-- For an arbitrary pair, on the independent side the entire lower
intersection is the intersection of the two positive cones. -/
theorem independent_pair_intersection (ad : AD M) (c : CountableIn M I)
    (q : CountableIn M J) (f : Family M I J H) {j k : M.obj}
    (hj : M.mem j J) (hk : M.mem k J)
    (p : PairLaw M I a (read M H j) (read M H k)) :
    Typical M I (fun r => ∀ d,
      (Lower M d (Output M I a (read M H j) r) ∧ Lower M d (Output M I a (read M H k) r)) ↔
      (C M I a (read M H j) d ∧ C M I a (read M H k) d)) := by
  obtain ⟨S,_,_,_,_,_,_,u,_⟩ := common_lower_domain ad c q a f
  have z : Typical M I (Domain M I J a H S S) := u.imp fun _ _ h => h.1
  apply (typical_pair z (independent_no_common ad c f z hj hk p)).imp
  intro r _ v d
  have inc := v.1.2.2.2.2
  refine ⟨fun h => ?_,fun h => ⟨inc j hj _ h.1,inc k hk _ h.2⟩⟩
  have g : ∀ l, M.mem l (M.pair j k) → C M I a (read M H l) d := by
    apply byContradiction
    intro miss
    obtain ⟨x,hx,_⟩ := h.1
    apply v.2
    refine ⟨d,⟨x,hx.symm⟩,?_,miss⟩
    intro l hl
    rcases (M.pair_spec _ _ _).mp hl with rfl|rfl
    · exact h.1
    exact h.2
  exact ⟨g _ ((M.pair_spec _ _ _).mpr (.inl rfl)),g _ ((M.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU223FO

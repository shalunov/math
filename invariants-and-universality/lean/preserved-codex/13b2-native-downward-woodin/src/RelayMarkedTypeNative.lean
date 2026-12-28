import SharpLiteralDef
import RelayGameRoleShiftNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {C E D S R U e : V.obj}

def typeTruth (V : ZFCModel.{0}) (C S a T : V.obj) : Prop :=
  ∀ c, V.mem c T ↔ V.mem c C ∧ V.mem (V.ordered c a) S

theorem actual_type_section (V : ZFCModel.{0}) (C S a : V.obj) :
    ∃ T, typeTruth V C S a T := by
  obtain ⟨T,d⟩ := V.cut C (push a (V.env S))
    (fun s => ∃ z, z = V.ordered (s 0) (s 1) ∧ V.mem z (s 2)) (by sets16410)
  exact ⟨T,fun c => (d _).trans (and_congr Iff.rfl
    ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩)⟩

theorem type_section_unique {C S a T T' : V.obj}
    (h : typeTruth V C S a T) (k : typeTruth V C S a T') : T = T' :=
  V.laws.ext _ _ (fun c => (h c).trans (k c).symm)

theorem actual_type_restriction {C C' S a T : V.obj}
    (h : typeTruth V C S a T) (ι : V.sub C' C) :
    ∃ T', typeTruth V C' S a T' ∧
      ∀ c, V.mem c T' ↔ V.mem c C' ∧ V.mem c T := by
  obtain ⟨T',k⟩ := actual_type_section V C' S a
  refine ⟨T',k,fun c => (k _).trans ?_⟩
  constructor
  · rintro ⟨cc,tr⟩
    exact ⟨cc,(h _).mpr ⟨ι _ cc,tr⟩⟩
  · rintro ⟨cc,tr⟩
    exact ⟨cc,((h _).mp tr).2⟩

/-- An actual type table over one represented family of formula/assignment
requests, including requests with nonstandard internal code ranks. -/
theorem actual_type_requests (e₀ : V.Map e R D) (S : V.obj) :
    ∃ T, ∀ r, V.mem r T ↔ V.mem r R ∧ V.mem (V.app e r) S := by
  obtain ⟨T,d⟩ := V.cut R (push e (V.env S))
    (fun s => ∃ z, V.atPair (s 1) (s 0) z ∧ V.mem z (s 2)) (by sets16410)
  refine ⟨T,fun r => (d _).trans ?_⟩
  refine and_congr_right fun rr => ?_
  exact ⟨fun ⟨z,m,u⟩ => (map_at e₀ m).symm ▸ u,
    fun u => ⟨_,(e₀.2 _ rr).2,u⟩⟩

/-- Simultaneous type extraction from an actual internally built ranked
syntax truth table and any marked environment of the interpreted model.
This does not identify the ranked codes with a different canonical grammar. -/
theorem sharp_literal_marked_types (V : ZFCModel.{0}) (U Par : V.obj) :
    ∃ Codes E D K A L R Q H S,
      (∀ a, V.mem a E ↔ V.Map a V.omega U) ∧
      V.Product Codes E D ∧ V.Map K Codes V.omega ∧
      (∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i) ∧
      ∀ a, V.Map a V.omega U → (∃ T, typeTruth V Codes S a T) := by
  obtain ⟨_,C,K,_,_,_,_,_,_,_,_,E,D,A,L,R,Q,H,_,S,_,_,
    _,rank,_,_,_,_,_,_,_,_,_,env,nodes,_,_,truth,_,_⟩ :=
      sharp_literal_def_step V U Par
  exact ⟨C,E,D,K,A,L,R,Q,H,S,env,nodes,rank,truth,fun a _ => actual_type_section V C S a⟩

end IU13B2.Dyadic.InternalTree.Loom

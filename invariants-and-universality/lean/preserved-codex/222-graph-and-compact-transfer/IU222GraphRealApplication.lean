import IU222GraphRealFacade

/-! A model whose original application notation already reads unique
graph values has exactly the same genuine map objects before normalization. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU222FO.GraphRealFacade
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4200

def LawfulApplication (M : Model.{u}) :=
  ∀ f x y : M.obj, M.atPair f x y →
    (∀ z, M.atPair f x z → z = y) → M.app f x = y

theorem withRead_is_lawful (M : Model.{u}) :
    ∀ f x y : (withRead M).obj, (withRead M).atPair f x y →
      (∀ z, (withRead M).atPair f x z → z = y) → (withRead M).app f x = y :=
  fun _ _ _ => withRead_application M

theorem pair_value_unique {f a : M.obj} {v : M.obj → M.obj}
    (h : ∀ t, M.mem t f → ∃ x, M.mem x a ∧ t = M.ordered x (v x))
    {x y : M.obj} (e : M.atPair f x y) : y = v x := by
  obtain ⟨q,_,d⟩ := h _ e
  obtain ⟨b,c⟩ := op_inj (M:=M) d
  exact c.trans (congrArg v b.symm)

theorem original_app_eq_read_of_map {f a b : M.obj}
    (h : M.toSets.Map f a b) {x : M.obj} (hx : M.mem x a) :
    M.app f x = read M f x := by
  symm
  apply pick_spec (p:=M.atPair f x) (h.2 x hx).2
  exact fun _ e => pair_value_unique h.1 e

theorem original_app_eq_read_of_facade_map (law : LawfulApplication M)
    {f a b : M.obj} (h : (withRead M).Map f a b) {x : M.obj} (hx : M.mem x a) :
    M.app f x = read M f x :=
  law f x _ (h.2 x hx).2 (fun _ e => pair_value_unique h.1 e)

theorem original_map_iff_facade_map (law : LawfulApplication M) (f a b : M.obj) :
    M.toSets.Map f a b ↔ (withRead M).Map f a b := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_,fun x hx => ?_⟩
    · obtain ⟨x,hx,r⟩ := h.1 t ht
      exact ⟨x,hx,r.trans (congrArg (M.ordered x) (original_app_eq_read_of_map h hx))⟩
    · change M.mem (read M f x) b ∧ M.atPair f x (read M f x)
      rw [← original_app_eq_read_of_map h hx]
      exact h.2 x hx
  · intro h
    refine ⟨fun t ht => ?_,fun x hx => ?_⟩
    · obtain ⟨x,hx,r⟩ := h.1 t ht
      exact ⟨x,hx,r.trans (congrArg (M.ordered x) (original_app_eq_read_of_facade_map law h hx).symm)⟩
    · change M.mem (M.app f x) b ∧ M.atPair f x (M.app f x)
      rw [original_app_eq_read_of_facade_map law h hx]
      exact h.2 x hx

theorem original_binaryMap_iff_characteristic (law : LawfulApplication M) (f : M.obj) :
    M.toSets.Map f M.omega M.toSets.two ↔ ∃ r : Real M, characteristicGraph r = f ∧
      ∀ x : Real M, characteristicGraph x = f → x = r := by
  rw [original_map_iff_facade_map law]
  exact binaryGraph_iff_characteristic f

end IU222FO.GraphRealFacade

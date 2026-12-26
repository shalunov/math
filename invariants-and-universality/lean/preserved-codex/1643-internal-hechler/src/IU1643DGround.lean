import IU1643DLists

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}
def actualAxes (M : Set V) := Rect (rows M) (cols M) (colors M)
def groundQ := baseAxes.B.powerset
def test := writeGuest (fun _ _ => k₀)
def groundData : Set V :=
  {groundQ,test,baseAxes.square,baseAxes.input,baseAxes.B,baseAxes.C,baseAxes.R}

theorem small_ground : groundData.Countable :=
  ((((((Set.countable_singleton _).insert _).insert _).insert _).insert _).insert _).insert _

theorem groundQ_card : groundQ.card = 2 ^ κ₀ := by
  have b : baseAxes.B.card = κ₀ := (carrier_card (encode K)).trans (label_card _)
  rw [groundQ,ZFSet.card_powerset,b]

theorem param_map (g : Ground D M G) (q : V) :
    (parameters baseAxes q).map (πM M) = parameters (actualAxes M) (πM M q) := by
  have e {X Y : Type} (i : X ↪ V) (j : Y ↪ V) :
      πM M (spanV i j) = (axis M i).prod (axis M j) := by
    rw [← tensor_range]
    exact product_axis g i j
  have i : πM M baseAxes.input = (actualAxes M).input := e (encode ℕ) (encode A)
  have d : πM M baseAxes.square = (actualAxes M).square := e (encode K) (encode K)
  simp only [parameters,List.map_cons,List.map_nil,i,d]
  rfl

open IUActualGroundForcing.Membership in
def powerForm := (IUActualGroundForcing.Membership.A fun z =>
  equiv (member z (bound 1)) (Ab z fun y => member y (bound 0))) 2

theorem power_truth (g : Ground D M G) (hq : groundQ ∈ M) (hb : baseAxes.B ∈ M) :
    ∀ z : V, z ∈ πM M groundQ ↔ z ∈ world g ∧ z ⊆ colors M := by
  have t := transfer g powerForm (l := [groundQ,baseAxes.B]) (by simp [elem,hq,hb])
  have a : ambient [groundQ,baseAxes.B] powerForm := fun z => (show z ∈ groundQ ↔ z ⊆ baseAxes.B from ZFSet.mem_powerset)
  have b : ∀ z ∈ world g, z ∈ πM M groundQ ↔ z ⊆ colors M := t.mpr a
  intro z
  exact ⟨fun h => ⟨world_down g (π_world g hq) h,
    (b _ (world_down g (π_world g hq) h)).mp h⟩,fun h => (b _ h.1).mpr h.2⟩

theorem ground_truth (g : Ground D M G) (sub : groundData ⊆ M)
    (no : ¬ Single none baseAxes) (low : ExactList κ₀ ℕ A (2 ^ κ₀)) :
    ¬ Single (some (world g)) (actualAxes M) ∧
    Minimum (some (world g)) (actualAxes M) (πM M groundQ) ∧
    BMap (actualAxes M).input (actualAxes M).B (πM M test) := by
  simp only [groundData, Set.insert_subset_iff, Set.singleton_subset_iff] at sub
  obtain ⟨hq,ht,hs,hi,hb,hc,hr⟩ := sub
  have p (q : V) (h : q ∈ M) : elem M (parameters baseAxes q) := by
    simp [elem,parameters,h,hs,hi,hb,hc,hr]
  have a := transfer g hostFormula (p _ hq)
  have b := transfer g minimumFormula (p _ hq)
  have c := transfer g testFormula (p _ ht)
  rw [param_map g,host_eval,host_ambient] at a
  rw [param_map g,minimum_eval,minimum_ambient] at b
  rw [param_map g,test_eval,test_ambient] at c
  exact ⟨fun h => no (a.mp h),b.mpr (ambient_minimum _ (groundQ_card.symm ▸ low)),
    c.mpr (guest_map _)⟩

end
end InvariantsUniversality.FixedMoving.Decoder

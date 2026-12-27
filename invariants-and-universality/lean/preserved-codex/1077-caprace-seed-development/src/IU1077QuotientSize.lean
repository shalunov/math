import IU1077ChamberOrders
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence

def vertexEnum : (Unit ⊕ Unit ⊕ Slot) ≃ V where
  toFun
    | .inl _ => .a
    | .inr (.inl _) => .b
    | .inr (.inr i) => .c i
  invFun
    | .a => .inl ()
    | .b => .inr (.inl ())
    | .c i => .inr (.inr i)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by intro v; cases v <;> rfl

def edgeEnum : (Unit ⊕ Slot ⊕ Slot) ≃ Edge where
  toFun
    | .inl _ => .ab
    | .inr (.inl i) => .ac i
    | .inr (.inr i) => .bc i
  invFun
    | .ab => .inl ()
    | .ac i => .inr (.inl i)
    | .bc i => .inr (.inr i)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by intro e; cases e <;> rfl

local instance : Fintype V := Fintype.ofEquiv _ vertexEnum
local instance : Fintype Edge := Fintype.ofEquiv _ edgeEnum
local instance : Finite Q := Nat.finite_of_card_ne_zero (size_Q.trans_ne (by decide))

theorem vertex_counts :
    Nat.card (Q ⧸ V.a.K.map ρ) = 343 ∧ Nat.card (Q ⧸ V.b.K.map ρ) = 146 ∧
    ∀ i, Nat.card (Q ⧸ (V.c i).K.map ρ) = 3577 := by
  have hh (v) := cosets (v := v) le_rfl
  refine ⟨?_,?_,fun i => ?_⟩
  · have hw := hh .a
    rw [V.K,card_first] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw
  · have hw := hh .b
    rw [V.K,card_second] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw
  have hw := hh (.c i)
  rw [V.K,card_third] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw

theorem edge_counts :
    Nat.card (Q ⧸ Edge.ab.K.map ρ) = 50078 ∧
    (∀ i, Nat.card (Q ⧸ (Edge.ac i).K.map ρ) = 25039) ∧
    ∀ i, Nat.card (Q ⧸ (Edge.bc i).K.map ρ) = 7154 := by
  have hh (e : Edge) := cosets e.lo
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · have hw := hh .ab
    rw [Edge.K,card_bot] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw
  · have hw := hh (.ac i)
    rw [Edge.K,A,Nat.card_zpowers,order_a] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw
  have hw := hh (.bc i)
  rw [Edge.K,B,Nat.card_zpowers,order_b] at hw; exact Nat.eq_of_mul_eq_mul_right (by decide) hw

theorem node_count : Nat.card (Node ρ) = 32682 := by
  let f := fun v : V => Nat.card (Q ⧸ v.K.map ρ)
  rw [Node,Nat.card_sigma,← Fintype.sum_equiv vertexEnum (fun i => f (vertexEnum i)) f
    (fun _ => rfl),Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
  change f .a + (f .b + ∑ i, f (.c i)) = _
  simp [f,vertex_counts.1,vertex_counts.2.1,vertex_counts.2.2,Slot]

abbrev Sides := Σ e : Edge, Q ⧸ e.K.map ρ

theorem side_count : Nat.card Sides = 339815 := by
  let f := fun e : Edge => Nat.card (Q ⧸ e.K.map ρ)
  rw [Sides,Nat.card_sigma,← Fintype.sum_equiv edgeEnum (fun i => f (edgeEnum i)) f
    (fun _ => rfl),Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
  change f .ab + ((∑ i, f (.ac i)) + ∑ i, f (.bc i)) = _
  simp [f,edge_counts.1,edge_counts.2.1,edge_counts.2.2,Slot]

def orient : Dart ρ ≃ Sides × Bool where
  toFun d := (⟨d.1.1,d.2⟩,d.1.2)
  invFun p := ⟨(p.1.1,p.2),p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cell_count : Nat.card (Triangle Q) = 450702 := by
  rw [Triangle,Nat.card_prod,size_Q,Slot,Nat.card_fin]

theorem finite_quotient :
    Finite (Node ρ) ∧ Finite (Dart ρ) ∧ Finite (Triangle Q) ∧
    Nat.card (Node ρ) + Nat.card (Triangle Q) = Nat.card Sides + 143569 := by
  refine ⟨by unfold Node; infer_instance,by unfold Dart; infer_instance,
    by unfold Triangle; infer_instance,?_⟩
  rw [node_count,cell_count,side_count]

end Incidence

end
end IU1077.Cap.Development

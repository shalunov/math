import IU1077EdgeMoves
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
open Route
variable {G : Type} [Group G] (f : E →* G) {u v : V}

/-- Recharting along an edge does not introduce a geometric move.
The two traversals are literally the same dart. -/
theorem trace_move {p q : Route u v} (h : Hom p q) (g : G) :
    Move f (node f u g) (node f v (g*f p.weight)) (trace f g p) (trace f g q) := by
  induction h generalizing g with
  | refl p => exact .same (travel_trace f p g)
  | symm h ih => rw [← h.weight_eq]; exact (ih g).symm
  | trans h _ ip iq =>
    apply Move.trans (ip _)
    rw [h.weight_eq]
    exact iq _
  | comp h _ ip iq =>
    rw [weight,map_mul,← mul_assoc,trace,trace,← h.weight_eq]
    exact .chain (ip _) (iq _)
  | assoc p q r =>
    apply Move.trans (.same (travel_trace f ((p ⬝ q) ⬝ r) g))
    have he : trace f g ((p ⬝ q) ⬝ r) = trace f g (p ⬝ q ⬝ r) := by
      simp only [trace,List.append_assoc,weight,map_mul,mul_assoc]
    rw [← he]
    exact .same (travel_trace _ _ _)
  | left p =>
    simp only [trace,weight,map_one,one_mul,mul_one,List.nil_append]
    exact .same (travel_trace _ _ _)
  | right p =>
    simp only [trace,weight,mul_one,List.append_nil]
    exact .same (travel_trace _ _ _)
  | identity v => rw [trace,trace,weight,rechart]; exact .same (.idle _)
  | product v x y =>
    change Move f _ (node f v (g * f (x*y : v.K).val)) [] []
    rw [rechart]
    exact .same (.idle _)
  | out e =>
    simp only [trace,weight,mul_one,map_one,List.cons_append,List.nil_append]
    exact .cancel e true g
  | ret e =>
    simp only [trace,weight,mul_one,map_one,List.cons_append,List.nil_append]
    exact .cancel e false g
  | triangle i =>
    simp only [trace,weight,mul_one,map_one,List.cons_append,List.nil_append]
    exact .face i g
  | slide e x =>
    have he : (e.startInc x).val = x.val := rfl
    simp only [trace,weight,mul_one,he,List.nil_append,List.append_nil,reedge]
    rw [show node f e.dst (g * f x.val) = node f e.dst g from rechart f _ _ (e.endInc x)]
    exact .same (.step e true g)

/-- Any two vertex points in the coset complex are joined by a path. -/
theorem connected (hf : Surjective f) (U W : Node f) : ∃ r, Travel f U W r := by
  obtain ⟨u,a,rfl⟩ := every_node f U
  obtain ⟨v,b,rfl⟩ := every_node f W
  obtain ⟨g,hg⟩ := hf (a⁻¹*b)
  obtain ⟨p,hp⟩ := realize_weight u v g
  have h := travel_trace f p a
  rw [hp,hg,mul_inv_cancel_left] at h
  exact ⟨_,h⟩

abbrev up : E →* E := MonoidHom.id E

/-- Simple connectedness of the actual development, in the
combinatorial edge-path model. -/
theorem contract {x : Node up} {r : List (Dart up)} (h : Travel up x x r) :
    Move up x x r [] := by
  obtain ⟨v,g,rfl⟩ := every_node up x
  obtain ⟨p,hp,rfl⟩ := encode up h
  have he : p.weight = 1 := mul_left_cancel (hp.trans (mul_one g).symm)
  have hm := trace_move up (equivalence.mpr (show p.weight = (stay v).weight from he)) g
  rw [hp] at hm
  exact hm

theorem same_ends {x y : Node up} {r t : List (Dart up)}
    (hr : Travel up x y r) (ht : Travel up x y t) : Move up x y r t := by
  obtain ⟨u,g,rfl⟩ := every_node up x
  obtain ⟨v,h,rfl⟩ := every_node up y
  obtain ⟨p,hp,rfl⟩ := encode up hr
  obtain ⟨q,hq,rfl⟩ := encode up ht
  have he : p.weight = q.weight := mul_left_cancel (hp.trans hq.symm)
  have hm := trace_move up (equivalence.mpr he) g
  rwa [hp] at hm

end Incidence

end
end IU1077.Cap.Development

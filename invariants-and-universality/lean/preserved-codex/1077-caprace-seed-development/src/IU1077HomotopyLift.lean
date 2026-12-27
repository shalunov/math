import IU1077UniquePathLift
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
open Route

theorem lift_move {X Y : Node ρ} {p q : List (Dart ρ)} (h : Move ρ X Y p q)
    (x : Node up) (hx : project x = X) :
    ∃ y r s, project y = Y ∧ Move up x y r s ∧
      r.map projectEdge = p ∧ s.map projectEdge = q := by
  induction h generalizing x with
  | same h =>
    obtain ⟨y,r,hy,hr,he⟩ := lift_path h _ hx
    exact ⟨y,r,r,hy,.same hr,he,he⟩
  | symm _ ih =>
    obtain ⟨y,r,s,hy,h,hr,hs⟩ := ih _ hx
    exact ⟨y,s,r,hy,h.symm,hs,hr⟩
  | trans _ _ ip iq =>
    obtain ⟨y,r,s,hy,h,hr,hs⟩ := ip _ hx
    obtain ⟨z,t,u,_,k,ht,hu⟩ := iq _ hx
    obtain ⟨rfl,rfl⟩ := lift_unique h.valid.2 k.valid.1 (hs.trans ht.symm)
    exact ⟨_,_,_,hy,h.trans k,hr,hu⟩
  | chain _ _ ip iq =>
    obtain ⟨y,r,s,hy,h,rfl,rfl⟩ := ip _ hx
    obtain ⟨z,t,u,hz,k,rfl,rfl⟩ := iq _ hy
    exact ⟨_,_,_,hz,.chain h k,List.map_append,List.map_append⟩
  | cancel e s g =>
    obtain ⟨a,⟨rfl,rfl⟩,_⟩ := lift_frame hx
    exact ⟨_,_,_,rfl,.cancel e s a,rfl,rfl⟩
  | face i g =>
    obtain ⟨a,⟨rfl,rfl⟩,_⟩ := lift_frame hx
    exact ⟨_,_,_,rfl,.face i a,rfl,rfl⟩

theorem Move.projected {x y : Node up} {r s : List (Dart up)} (h : Move up x y r s) :
    Move ρ (project x) (project y) (r.map projectEdge) (s.map projectEdge) := by
  induction h with
  | same h => exact .same h.projected
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | chain _ _ h k => rw [List.map_append,List.map_append]; exact .chain h k
  | cancel e s g => exact .cancel e s (ρ g)
  | face i g => exact .face i (ρ g)

/-- The two directions use unique lifting and the already established
contraction upstairs, respectively. -/
theorem lift_endpoint {x y z : Node up} {r s : List (Dart up)}
    (h : Travel up x y r) (k : Travel up x z s) :
    Move ρ (project x) (project y) (r.map projectEdge) (s.map projectEdge) ↔ y = z := by
  constructor
  · intro hm
    obtain ⟨u,t,w,_,ht,ha,hb⟩ := lift_move hm x rfl
    exact (lift_unique ht.valid.1 h ha).1.symm.trans (lift_unique ht.valid.2 k hb).1
  rintro rfl
  exact (same_ends h k).projected

theorem trace_map {u v : V} (p : Route u v) (g : E) :
    (trace up g p).map projectEdge = trace ρ (ρ g) p := by
  induction p generalizing g with
  | stay | change | go | back => rfl
  | join p q ip iq =>
    rw [trace,List.map_append,ip,iq,map_mul,trace]
    rfl

theorem deck_coordinates (v : V) {a b : E} (he : node up v a = node up v b)
    (hs : ρ a = ρ b) : a = b := by
  have hc : project (node up v a) = node ρ v (ρ a) := rfl
  exact (lift_frame hc).unique ⟨rfl,rfl⟩ ⟨he.symm,hs.symm⟩

theorem compare_loops {p q : Based} (h : ρ (endHom p) = ρ (endHom q)) :
    node up .a (endHom p) = node up .a (endHom q) ↔ p = q :=
  ⟨fun he => comparison.injective (deck_coordinates .a he h),fun he => he ▸ rfl⟩

end Incidence

end
end IU1077.Cap.Development

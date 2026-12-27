import IU1077ChartRelators
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Route

theorem onA : develop.comp dihedral = viaA := by
  apply PresentedGroup.ext
  intro i
  change develop (dihedral (gen i)) = viaA (gen i)
  have fold (j : Letter) : viaA (gen j) = vertexHom .a ⟨dihedral (gen j),gen j,rfl⟩ := rfl
  rw [dihedral_gen]
  cases i with
  | T | R => exact develop_gen _
  | X | Y | Z =>
    rw [fold]
    have h (u : V.a.K) (hu : u.val = 1) : vertexHom .a u = 1 :=
      (congrArg (vertexHom .a) (show u = 1 from Subtype.ext hu)).trans (map_one _)
    rw [h _ (by exact dihedral_gen _)]
    exact map_one _

theorem onB : develop.comp heisenberg = viaB := by
  apply PresentedGroup.ext
  intro i
  change develop (heisenberg (gen i)) = viaB (gen i)
  have fold (j : Letter) : viaB (gen j) =
      vertexHom .b ⟨heisenberg (gen j),gen j,rfl⟩ := rfl
  rw [heisenberg_gen]
  cases i with
  | X | Y | Z => exact develop_gen _
  | T | R =>
    rw [fold]
    have h (u : V.b.K) (hu : u.val = 1) : vertexHom .b u = 1 :=
      (congrArg (vertexHom .b) (show u = 1 from Subtype.ext hu)).trans (map_one _)
    rw [h _ (by exact heisenberg_gen _)]
    exact map_one _

theorem develop_vertex (v : V) (g : v.K) : develop g.val = vertexHom v g := by
  have ha (a : V.a.K) : develop a.val = vertexHom .a a := by
    obtain ⟨_,u,rfl⟩ := a
    exact DFunLike.congr_fun onA u
  have hb (b : V.b.K) : develop b.val = vertexHom .b b := by
    obtain ⟨_,u,rfl⟩ := b
    exact DFunLike.congr_fun onB u
  cases v with
  | a => exact ha g
  | b => exact hb g
  | c i => exact small_factor ha hb i g

theorem weight_wrap {u v : V} (p : Route u v) :
    develop (weight p) = wrap (cls p) := by
  induction p with
  | stay v => exact (map_one develop).trans (wrap_unit v).symm
  | change v g => exact develop_vertex v g
  | go e => exact (map_one develop).trans (wrap_go e).symm
  | back e => exact (map_one develop).trans (wrap_back e).symm
  | join p q a b =>
    change develop (weight p * weight q) = wrap (cat (cls p) (cls q))
    rw [map_mul,wrap_cat,a,b]

theorem develop_end (p : Based) : develop (endHom p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact (weight_wrap p).trans (wrap_based _)

def comparison : Based ≃* E :=
  { endHom with
    invFun := develop
    left_inv := develop_end
    right_inv := fun x => DFunLike.congr_fun end_develop x }

theorem equivalence {u v : V} {p q : Route u v} : Hom p q ↔ weight p = weight q := by
  refine ⟨Hom.weight_eq,fun h => cls_eq.mp (wrap_inj ?_)⟩
  rw [← weight_wrap,← weight_wrap,h]

theorem realize_weight (u v : V) (g : E) : ∃ p : Route u v, p.weight = g := by
  let a := unwrap u v (develop g)
  have h : readClass a = g := by
    have h₁ (s : V) : readClass (cls (stem s)) = 1 := by cases s <;> rfl
    have h₂ (s : V) : readClass (cls (rev (stem s))) = 1 := by cases s <;> rfl
    have he : readClass (develop g) = g := DFunLike.congr_fun end_develop g
    unfold a unwrap
    rw [read_cat,read_cat,h₁,h₂,he,one_mul,mul_one]
  exact ⟨a.out,(congrArg (readClass (u := u) (v := v)) (Quotient.out_eq a)).trans h⟩
end Route

end
end IU1077.Cap.Development

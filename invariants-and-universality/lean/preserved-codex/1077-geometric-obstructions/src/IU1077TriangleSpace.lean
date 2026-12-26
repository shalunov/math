import IU1077LocalGirth
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Subgroup

/-- Open strata of the nine triangles glued along their common edge.
The two coordinates on an open face are the coefficients at b and c.
A side parameter gives the coefficient at its second endpoint. -/
abbrev UnitOpen := {s : ℝ // 0 < s ∧ s < 1}
abbrev OpenFace := {z : ℝ × ℝ // 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}
inductive Shape where
  | va
  | vb
  | vc (i : Slot)
  | ab (s : UnitOpen)
  | ac (i : Slot) (s : UnitOpen)
  | bc (i : Slot) (s : UnitOpen)
  | face (i : Slot) (z : OpenFace)

def small (i : Slot) := closure {b (vec i),a (refl i)}

theorem small_local (i : Slot) : Local (small i) :=
  Or.inr (Or.inr ⟨(vec i,refl i),paired i,rfl⟩)

def Shape.fix : Shape → Subgroup E
  | .va => dihedral.range
  | .vb => heisenberg.range
  | .vc i => small i
  | .ac i _ => A i
  | .bc i _ => B i
  | _ => ⊥

theorem Shape.vertex (s : Shape) : ∃ H, Local H ∧ s.fix ≤ H := by
  cases s with
  | va => exact ⟨_,Or.inl rfl,le_rfl⟩
  | vb => exact ⟨_,Or.inr (Or.inl rfl),le_rfl⟩
  | vc i => exact ⟨_,small_local i,le_rfl⟩
  | ac i _ =>
    exact ⟨_,small_local i,zpowers_le.mpr (subset_closure (Set.mem_insert_of_mem _ rfl))⟩
  | bc i _ =>
    exact ⟨_,small_local i,zpowers_le.mpr (subset_closure (Set.mem_insert _ _))⟩
  | ab | face => exact ⟨_,Or.inl rfl,bot_le⟩

/-- The set-theoretic realization. No metric is postulated. The
equivalence relation on chambers over s is equality of left cosets
modulo the corresponding face, edge or vertex group. -/
def Space := Σ s : Shape, E ⧸ s.fix

def atPoint (s : Shape) (u : E) : Space := ⟨s,QuotientGroup.mk u⟩

instance : MulAction E Space where
  smul g p := ⟨p.1,g • p.2⟩
  one_smul p := by
    rcases p with ⟨s,x⟩
    change (⟨s,(1:E) • x⟩ : Space) = _
    rw [one_smul]
  mul_smul g h p := by
    rcases p with ⟨s,x⟩
    change (⟨s,(g*h) • x⟩ : Space) = ⟨s,g • h • x⟩
    rw [mul_smul]

theorem act (s : Shape) (u g : E) : g • atPoint s u = atPoint s (g*u) := rfl

theorem same (s : Shape) (u v : E) :
    atPoint s u = atPoint s v ↔ u⁻¹*v ∈ s.fix := by
  unfold atPoint Space
  rw [Sigma.mk.inj_iff]
  simp only [heq_eq_eq,true_and,QuotientGroup.eq]

theorem chart (p : Space) : ∃ s u, p = atPoint s u := by
  rcases p with ⟨s,x⟩
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨s,u,rfl⟩

theorem fix_iff (g : E) (s : Shape) (u : E) :
    g • atPoint s u = atPoint s u ↔ u⁻¹*g*u ∈ s.fix := by
  rw [act,eq_comm,same,mul_assoc]

theorem stabilizer_local (p : Space) :
    ∃ u H, Local H ∧ ∀ g : E, g • p = p → u⁻¹*g*u ∈ H := by
  obtain ⟨s,u,rfl⟩ := chart p
  obtain ⟨H,hl,hf⟩ := s.vertex
  exact ⟨u,H,hl,fun g hg => hf ((fix_iff g s u).mp hg)⟩

theorem free_on_space (g : E) (hg : g ∈ Seed) (p : Space) (h : g • p = p) :
    g = 1 := by
  obtain ⟨u,H,hl,hf⟩ := stabilizer_local p
  exact no_local_kernel hg u⁻¹ hl (by rw [inv_inv]; exact hf _ h)

theorem chamber_inj (i : Slot) (z : OpenFace) :
    Function.Injective (atPoint (.face i z)) := by
  intro u v he
  exact inv_mul_eq_one.mp (mem_bot.mp ((same _ _ _).mp he))

end
end IU1077.Cap.Development

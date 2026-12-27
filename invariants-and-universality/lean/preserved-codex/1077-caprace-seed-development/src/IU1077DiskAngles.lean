import IU1077VertexAngles
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G] (f : E →* G)

def faceVertex (t : Triangle G) : Fin 3 → Node f
  | 0 => source f (baseSide f t)
  | 1 => target f (baseSide f t)
  | 2 => target f (leftSide f t)

theorem angular_sum (t : Triangle G) :
    ∑ i, angle (faceVertex f t i).1 = 11 := by rw [Fin.sum_univ_three]; rfl

/-- Local data used in the angle calculation. Vertices, corners and
faces are counted with multiplicity in the diagram. An interior link
is read as a closed nonbacktracking walk in the indicated chamber
link. No bound on a vertex degree is included. -/
structure Diagram (I B F : ℕ) where
  vertex : Fin I ⊕ Fin B → Node f
  face : Fin F → Triangle G
  degree : Fin I ⊕ Fin B → ℕ
  corners : (Σ v, Fin (degree v)) ≃ (Fin F × Fin 3)
  incident : ∀ j, vertex j.1 = faceVertex f (face (corners j).1) (corners j).2
  reduced : ∀ i, let x := vertex (.inl i)
                 ∃ h d n, Around f x.1 x h d n h ∧ degree (.inl i) = lengthUnit x.1 * n

namespace Diagram
variable {f} {I B F : ℕ} (D : Diagram f I B F)

def sector (v) := angle (D.vertex v).1 * D.degree v
def boundary := ∑ j, D.sector (.inr j)

theorem total : (∑ i, D.sector (.inl i)) + D.boundary = F * 11 := by
  have h := Fintype.sum_equiv D.corners (fun j => angle (D.vertex j.1).1)
    (fun p => angle (faceVertex f (D.face p.1) p.2).1) (fun j => by rw [D.incident j])
  rw [Fintype.sum_sigma,Fintype.sum_prod_type] at h
  simp only [angular_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  rw [Fintype.sum_sum_type] at h
  simpa only [boundary,sector,mul_comm] using h

theorem interior (hf : faithful f) : 24 * I + D.boundary ≤ 11 * F := by
  have hh : (∑ _i : Fin I, 24) ≤ ∑ i, D.sector (.inl i) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h,d,n,hw,he⟩ := D.reduced i
    rw [sector,he]
    exact local_angles f hf hw
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [mul_comm 11,← D.total,mul_comm 24]
  exact Nat.add_le_add_right hh _

/-- The remaining input is the ordinary edge pairing and Euler
characteristic of a triangulated disk. M counts its interior edges.
The conclusion charges one twelfth of π for every triangle. -/
theorem disk_bound (hf : faithful f) {M : ℕ}
    (pairing : (Fin F × Fin 3) ≃ ((Fin M × Fin 2) ⊕ Fin B))
    (euler : I + B + F = 1 + M + B) :
    F + 24 + D.boundary ≤ 12 * B := by
  have h := Fintype.card_congr pairing
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at h
  have := D.interior hf
  omega

theorem short_sector (hf : faithful f) {M : ℕ}
    (pairing : (Fin F × Fin 3) ≃ ((Fin M × Fin 2) ⊕ Fin B))
    (euler : I + B + F = 1 + M + B) :
    ∃ j, D.sector (.inr j) < 12 := by
  by_contra! he
  have h : (∑ _j : Fin B, 12) ≤ D.boundary :=
    Finset.sum_le_sum (fun j _ => he j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  have := D.disk_bound hf pairing euler
  omega

theorem upstairs_area (T : Diagram up I B F) {M : ℕ}
    (pairing : (Fin F × Fin 3) ≃ ((Fin M × Fin 2) ⊕ Fin B))
    (euler : I + B + F = 1 + M + B) : F + 24 + T.boundary ≤ 12 * B :=
  T.disk_bound upstairs_faithful pairing euler

theorem downstairs_area (T : Diagram ρ I B F) {M : ℕ}
    (pairing : (Fin F × Fin 3) ≃ ((Fin M × Fin 2) ⊕ Fin B))
    (euler : I + B + F = 1 + M + B) : F + 24 + T.boundary ≤ 12 * B :=
  T.disk_bound quotient_faithful pairing euler

end Diagram
end Incidence

end
end IU1077.Cap.Development

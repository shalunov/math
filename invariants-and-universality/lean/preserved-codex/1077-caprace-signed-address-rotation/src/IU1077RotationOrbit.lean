import IU1077SignedFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Literal permutation orbits of the side addresses. -/
abbrev RhoOrbit := Quotient (Equiv.Perm.SameCycle.setoid D.rho)

def orbit (a : D.Address) : D.RhoOrbit := Quotient.mk _ a

theorem finite_orbits : Finite D.RhoOrbit := by infer_instance

theorem orbit_eq_iff (a b : D.Address) :
    D.orbit a = D.orbit b ↔ ∃ m : ℕ, m < orderOf D.rho ∧ (D.rho ^ m) a = b := by
  constructor
  · intro h
    have e : D.rho.SameCycle a b := Quotient.exact h
    exact e.exists_pow_eq'
  rintro ⟨m,_,rfl⟩
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl D.rho a).pow_right

theorem orbit_step (a : D.Address) : D.orbit (D.rho a) = D.orbit a :=
  Quotient.sound (Equiv.Perm.SameCycle.refl D.rho a).apply_left

theorem tip_orbit (a : D.Address) : D.orbit (D.sigma a) = D.orbit (D.pair a) := by
  have h := D.orbit_step (D.pair a)
  rwa [D.rho_apply,D.matching.1 a] at h

theorem rho_power_joint (a : D.Address) (m : ℕ) :
    D.joint (D.site ((D.rho ^ m) a)).val = D.joint (D.site a).val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,D.rho_joint,ih]

theorem orbit_respects_joint (a b : D.Address) (h : D.rho.SameCycle a b) :
    D.joint (D.site a).val = D.joint (D.site b).val := by
  obtain ⟨m,rfl⟩ := h.exists_nat_pow_eq
  exact (D.rho_power_joint a m).symm

/-- Descend through the orbit quotient before applying the existing
equivalence between glued corners and the supported vertices. -/
def orbitCorner : D.RhoOrbit → D.Joint :=
  Quotient.lift (fun a => D.joint (D.site a).val) D.orbit_respects_joint

def orbitVertex (q : D.RhoOrbit) : ↥D.vertices := D.cornerEquiv (D.orbitCorner q)

theorem orbit_corner (a : D.Address) :
    D.orbitCorner (D.orbit a) = D.joint (D.site a).val ∧
    D.orbitCorner (D.orbit (D.pair a)) = D.joint ((D.site a).val+1) ∧
    D.orbitCorner (D.orbit (D.sigma a)) = D.joint ((D.site a).val+1) :=
  ⟨rfl,(D.joint_pair a).1,D.sigma_joint a⟩

theorem orbit_tail (a : D.Address) :
    (D.orbitVertex (D.orbit a)).val = D.tail (D.atSide a) :=
  (D.equiv_address a).1

theorem orbit_tip (a : D.Address) :
    (D.orbitVertex (D.orbit (D.pair a))).val = D.tip (D.atSide a) ∧
    (D.orbitVertex (D.orbit (D.sigma a))).val = D.tip (D.atSide a) := by
  rw [D.tip_orbit]
  exact and_self_iff.mpr ((D.orbit_tail (D.pair a)).trans (D.pair_endpoints a).1)

/-- The image consists precisely of vertices at actual side addresses.
A root or a stem contributes only through such an incidence. -/
theorem orbit_image (y : ↥D.vertices) :
    y ∈ Set.range D.orbitVertex ↔ ∃ a : D.Address, D.tail (D.atSide a) = y.val := by
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a,(D.orbit_tail a).symm⟩
  rintro ⟨a,e⟩
  exact ⟨D.orbit a,Subtype.ext ((D.orbit_tail a).trans e)⟩

theorem no_side_orbits (hf : D.faces.length = 0) (hn : D.perimeter.length = 0) :
    IsEmpty D.RhoOrbit := by
  refine ⟨fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | _ a =>
    obtain ⟨u,_,_⟩ := (D.empty_exterior hn).2 a
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt) hf

theorem empty_contour_orbits (h : D.ports = []) :
    IsEmpty D.RhoOrbit ∧ ∀ y : ↥D.vertices, y.val = D.root := by
  refine ⟨⟨fun q => ?_⟩,D.empty_vertices h⟩
  induction q using Quotient.inductionOn with
  | _ a =>
    have e : (D.site a).val < D.ports.length := (D.site a).isLt
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt e) (congrArg List.length h)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern

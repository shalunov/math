import IU1077RotationOrbit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- One full powered lap, read in order in the original triangular rim. -/
theorem triangle_lap (u : D.Face) :
    List.ofFn (fun j : Fin 3 => D.atSide ((D.sigma ^ j.val) (.inl (u,0)))) =
      D.outline (D.tile u).rim := by
  simp only [D.triangle_power,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem triangle_darts (u : D.Face) :
    List.ofFn (fun j : Fin 3 => D.readArrow (D.atSide ((D.sigma ^ j.val) (.inl (u,0))))) =
      List.ofFn (D.tile u).face.side := by
  apply congrArg List.ofFn
  funext j
  rw [D.triangle_power]
  exact ((D.oriented_tile u).2.2 j).2.2.1

/-- The initial forward index for the reverse lap is the final one. -/
theorem exterior_lap (hn : 0 < D.perimeter.length) :
    List.ofFn (fun i : Fin D.perimeter.length =>
      D.atSide ((D.sigma ^ i.val) (.inr (Fin.rev ⟨0,hn⟩)))) =
      D.perimeter.reverse.map D.reverseArrow := by
  rw [← D.exterior_walk.2]
  apply congrArg List.ofFn
  funext i
  exact congrArg D.atSide (D.exterior_power hn i)

/-- Original darts in the exterior orbit, including cyclic orientation. -/
theorem exterior_darts (hn : 0 < D.perimeter.length) :
    (List.ofFn (fun i : Fin D.perimeter.length =>
      D.atSide ((D.sigma ^ i.val) (.inr (Fin.rev ⟨0,hn⟩))))).map D.readArrow =
      r.reverse.map (flip f) := by
  have e : D.readArrow ∘ D.reverseArrow = flip f ∘ D.readArrow := funext D.reverse_label
  rw [D.exterior_lap hn,List.map_map,e,← List.map_map,List.map_reverse,D.literal_boundary.2]

/-- The signed permutation, the unchanged matching, and the resulting
finite orbit map all use the original addresses of this one pattern. -/
theorem rotation_readback :
    (∀ u : D.Face, ∀ j : Fin 3,
      D.sigma (.inl (u,j)) = .inl (u,following j) ∧
      ∀ b : D.Address, D.sigma.SameCycle (.inl (u,j)) b ↔ ∃ k, b = .inl (u,k)) ∧
    (∀ k : Fin D.perimeter.length,
      D.sigma (.inr k) = .inr (cyclicPrev k) ∧
      ∀ b : D.Address, D.sigma.SameCycle (.inr k) b ↔ ∃ j, b = .inr j) ∧
    ((∃ q : D.SigmaOrbit, ∃ t, D.signedEquiv q = .inr t) ↔ 0 < D.perimeter.length) ∧
    (∀ a : D.Address,
      D.tau a = D.pair a ∧ D.tau (D.tau a) = a ∧ D.tau a ≠ a ∧
      D.rho a = D.sigma (D.tau a) ∧
      D.tail (D.atSide (D.sigma a)) = D.tip (D.atSide a) ∧
      D.joint (D.site (D.sigma a)).val = D.joint ((D.site a).val+1) ∧
      D.joint (D.site (D.rho a)).val = D.joint (D.site a).val ∧
      D.tail (D.atSide (D.rho a)) = D.tail (D.atSide a)) ∧
    Finite D.RhoOrbit ∧
    (∀ a b : D.Address,
      D.orbit a = D.orbit b ↔ ∃ m : ℕ, m < orderOf D.rho ∧ (D.rho ^ m) a = b) ∧
    (∀ a : D.Address,
      D.orbitVertex (D.orbit a) = D.cornerEquiv (D.joint (D.site a).val) ∧
      (D.orbitVertex (D.orbit a)).val = D.tail (D.atSide a) ∧
      D.orbit (D.sigma a) = D.orbit (D.pair a) ∧
      (D.orbitVertex (D.orbit (D.pair a))).val = D.tip (D.atSide a) ∧
      (D.orbitVertex (D.orbit (D.sigma a))).val = D.tip (D.atSide a)) ∧
    (∀ y : ↥D.vertices, y ∈ Set.range D.orbitVertex ↔
      ∃ a : D.Address, D.tail (D.atSide a) = y.val) ∧
    (D.ports = [] → IsEmpty D.RhoOrbit ∧ ∀ y : ↥D.vertices, y.val = D.root) :=
  ⟨fun u j => ⟨D.sigma_triangle u j,D.triangle_class u j⟩,
   fun k => ⟨D.sigma_exterior k,D.exterior_class k⟩,
   D.exterior_exists,
   fun a => ⟨rfl,D.matching.1 a,D.matching.2 a,rfl,D.sigma_endpoints a,
     D.sigma_joint a,D.rho_joint a,D.rho_tail a⟩,
   D.finite_orbits,D.orbit_eq_iff,
   fun a => ⟨rfl,D.orbit_tail a,D.tip_orbit a,D.orbit_tip a⟩,
   D.orbit_image,D.empty_contour_orbits⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern

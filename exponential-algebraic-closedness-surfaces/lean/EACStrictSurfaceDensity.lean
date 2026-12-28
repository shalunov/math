module
public import EACPairedOpenSlice
public import EACSurfaceExistence16

@[expose] public section
noncomputable section
open Set Filter Topology

namespace EAC.ResultI

variable {n : ℕ} {V W : Set (Point n)} {R : Point n → Prop}

/-- A geometric generic torus fibre on which the prescribed paired polynomial
is still nonzero. -/
private theorem fiber_model_for_principal (sf : Surface V) (st : Strict V)
    {f : (Coord n → ℂ) → ℂ} (pr : Principal V R f) : ∃ W, FiberModel V R W := by
  classical
  obtain ⟨P, hP⟩ := as_polynomial pr.1
  obtain ⟨W, m, keep⟩ := fiber_model_preserve sf (selector_ranks sf st) (.root V) {P}
    (countable_singleton P)
  have live := pr.2.1
  simp_rw [hP] at live
  have retained := keep P (mem_singleton _) live
  refine ⟨W, m.realized, m.sub, m.closed, m.irred, m.fixed,
    ⟨f, pr.1, ?_, fun p hp => pr.2.2 p (m.sub hp)⟩, m.ranks, m.codim, m.defect⟩
  simpa only [hP] using retained

/-- The ordinary test depends only on the relative character dimensions.
Consequently it transfers between the generic fibres chosen for the ordinary
path and for the prescribed open. -/
private theorem fiberTest_transfer {W' : Set (Point n)} {R' : Point n → Prop}
    (m : FiberModel V R W) (m' : FiberModel V R' W') {X : Set (Vec n)}
    (test : FiberTest W X) : FiberTest W' X := by
  intro k hk hkn A hA
  rcases test k hk hkn A hA with ⟨a, b⟩ | b
  · exact Or.inl ⟨a, (m'.ranks k A _).mpr ((m.ranks k A _).mp b)⟩
  · exact Or.inr ((m'.ranks k A _).mpr ((m.ranks k A _).mp b))

namespace Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab
open Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock
open StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth

set_option maxHeartbeats 1400000 in
/-- The unequal-scale count supplies an actual exponential point satisfying
the exclusion carried by the two Laurent equations. -/
theorem served_of_sourced_contact (sf : Surface V) (st : Strict V)
    (contact : SourcedContact V R) : Served V R := by
  obtain ⟨w, wb, src⟩ := contact
  obtain ⟨K, _, _, q, hq, k, b, η, bank⟩ := sourced_unmasked_caller sf st w wb src
  dsimp only at bank
  obtain ⟨es, kp, kn, lo, hi, F, G, L, M, pf, _, kf, _, _, _, slow, fast, serve⟩ := bank
  obtain ⟨u, hu⟩ := w.realInput
  have codeNear : ∃ᶠ v in 𝓝 u,
      CodedPuncturedAt (fun z => w.s (unpack z)) (Freeze15.center v) ∧
      CodedPuncturedAt (jointPhysical w) (Freeze15.center v) :=
    (physical_code_near sf w wb u (w.inside u hu)).self_of_nhds
  obtain ⟨v, ⟨_, code⟩, hv⟩ := (codeNear.and_eventually (w.openBox.mem_nhds hu)).exists
  obtain ⟨r, hr, finish⟩ := serve v (w.inside v hv) code
  obtain ⟨s, hs, mass⟩ := original_unmasked_positive hq sf st w wb η es kp kn lo hi
    L pf kf M.eqn slow fast v hv code
  have pos := lt_min hr hs
  exact finish (min r s) pos (min_le_left ..) (mass _ pos (min_le_right ..))

end Weighted15.Divisor16

/-- On a strict n-fold over an additive surface both branches of the contact
selector serve the specified principal open of the full paired variety. -/
theorem strict_surface_serves_principal (sf : Surface V) (st : Strict V)
    {f : (Coord n → ℂ) → ℂ} (pr : Principal V R f) : Served V R := by
  obtain ⟨W, m, windows⟩ :=
    StrictCone.OrdLift16.ordinary_windows_for_principal_opens sf st (.root V)
  obtain ⟨W', m'⟩ := fiber_model_for_principal sf st pr
  obtain ⟨X, ic⟩ := StrictInitial.initial_exists sf st
  rcases with_generic sf.1.2.1 (fun _ _ _ _ _ hq =>
    Weighted15.BiProjective16.sourced_original_selector_weighted hq sf st m' pr ic) with ft | contact
  · obtain ⟨win⟩ := windows pr X ic (fiberTest_transfer m' m ft)
    exact win.lift (.of_forall (Normal14.window_regular sf.1.1 sf.1.2.1
      (Normal14.regular_open sf.1.1 sf.1.2.1 sf.2.1) win))
  · exact Weighted15.Divisor16.served_of_sourced_contact sf st contact

end EAC.ResultI

namespace EAC
open ResultI

/-- The strict surface clause of Theorem 1(ii), with the original polynomial
definition of density for the full pairs. -/
theorem strict_surface_exponential_density : StrictTarget := by
  intro n hn V hv dim st f hf live
  classical
  by_cases all : ∀ p ∈ V, f (coords p) ≠ 0
  · obtain ⟨x, hx⟩ := surface_exponential_algebraic_closedness n hn V hv dim.2
    exact ⟨x, hx, all _ hx⟩
  obtain ⟨W, sub, hw, fold, dimW, strictW, liveW⟩ := slice_paired_open hn hv dim hf live
  let R (p : Point n) := f (coords p) ≠ 0
  have pr : Principal W R f := ⟨hf, liveW, fun _ _ h => h⟩
  obtain ⟨x, hx, good⟩ := strict_surface_serves_principal ⟨hw, fold, dimW⟩ (strictW st) pr
  exact ⟨x, sub hx, good⟩

/-- Every proper relatively closed algebraic subset of the paired variety can
be avoided by an actual coordinatewise exponential point. -/
theorem strict_surface_avoids_closed {n : ℕ} (hn : 0 < n) {V E : Set (Point n)}
    (hc : ClosedG V) (hi : Irred V) (hf : Free V) (st : Strict V) (dim : AddDim V 2)
    (ce : ClosedG E) (proper : E ⊂ V) : ∃ x : Vec n, graph x ∈ V ∧ graph x ∉ E := by
  obtain ⟨p, hp, outside⟩ := Set.exists_of_ssubset proper
  have separating : ∃ f, Poly f ∧ (∀ q ∈ E, f (coords q) = 0) ∧ f (coords p) ≠ 0 := by
    by_contra! h
    exact outside (ce.2 p (hc.1 p hp) h)
  obtain ⟨f, poly, van, live⟩ := separating
  obtain ⟨x, hx, nz⟩ := strict_surface_exponential_density n hn V ⟨hc, hi, hf, st.1⟩
    dim st f poly ⟨p, hp, live⟩
  exact ⟨x, hx, fun he => nz (van _ he)⟩

#print axioms strict_surface_exponential_density
#print axioms strict_surface_avoids_closed

end EAC
end

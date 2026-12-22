module
public import PrincipalPieces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14 Trace14
variable {I : Type} {p q n r : ℕ}

/-- A full inverse rank is charted across its discontinuities too; on the exceptional
set one parametrizes the graph directly instead of claiming a continuous local inverse. -/
theorem rank_cover [Fintype I] (un : Local.Unary) {f g : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (hg : SliceGraph true g) (hr : 0 < r) :
    ∃ K B, ∀ x, cover 2 r K B (flipped (g x) '' invDom f g (2*r+1) x) := by
  let A x := invDom f g (2*r+1) x
  let U x := smoothLocus 0 g x
  let S (j : Bool) (x : I → ℝ) := flipped (g x) '' (A x ∩ if j then U x else (U x)ᶜ)
  apply uniform_join S
  · intro j
    cases j
    · exact inv_bad_cover un hf hg _ hr
    exact inv_good_cover un hf hg hr
  rintro x z ⟨v,hv,rfl⟩
  by_cases h : v ∈ U x
  · exact ⟨true,v,⟨hv,h⟩,rfl⟩
  exact ⟨false,v,⟨hv,h⟩,rfl⟩

/-- True-language scalar graphs in the three-dimensional box have uniform
surface charts, conditional only on the literal unary tameness of that language. -/
theorem tame_graph (un : Local.Unary) (hr : 0 < r) : GraphGate true r := by
  intro I _ f hf
  let N := 2*r+1
  obtain ⟨k,g,hg,rank⟩ := inverse_sheets un hf N
  let S (j : Fin k ⊕ Bool) (x : I → ℝ) : Set (Space 3) :=
    j.elim (fun i => flipped (g i x) '' invDom f (g i) N x)
       (fun b => orig (f x) '' (if b then low f N x else badSet f N x))
  apply uniform_join S
  · rintro (i|b)
    · exact rank_cover un hf (hg i) hr
    cases b
    · exact exc_cover un hf _ hr
    exact low_cover un hf hr
  intro x z hz
  let v := Fin.tail z
  have e : orig (f x) v = z := by
    funext j;fin_cases j
    · exact hz.2
    · rfl
    rfl
  have box : v ∈ allowed f x := by change inBox (orig (f x) v);rw [e];exact hz.1
  by_cases smooth : v ∈ smoothLocus N f x
  · by_cases shallow : |delta 1 (f x) v| ≤ 1
    · exact ⟨.inr true,v,⟨box,smooth,shallow⟩,e⟩
    let w := xy (v 0) (f x v)
    have eta : xy (v 0) (v 1) = v := by funext i;fin_cases i <;> rfl
    have hh : invRel f N (Sum.elim x w) 0 (v 1) := by
      change xy (v 0) (v 1) ∈ allowed f x ∧ xy (v 0) (v 1) ∈ smoothLocus N f x ∧
        ¬ |delta 1 (f x) (xy (v 0) (v 1))| ≤ 1 ∧ f x (xy (v 0) (v 1)) = f x v
      rw [eta]
      exact ⟨box,smooth,shallow,rfl⟩
    obtain ⟨i,hi⟩ := rank x w (v 1) hh
    refine ⟨.inl i,w,?_,?_⟩
    · change invRel f N (Sum.elim x w) 0 (g i x w)
      rwa [hi]
    rw [← e]
    funext j;fin_cases j
    · rfl
    · rfl
    exact hi
  exact ⟨.inr false,v,⟨box,smooth⟩,e⟩

theorem surface_unary_iff (hr : 0 < r) : UnitCharts 3 2 r ↔ Local.Unary :=
  ⟨unary_of_two hr,fun un => (surface_iff hr).mpr ⟨un,tame_graph un hr⟩⟩

/-- Rectangular mixed jets of every coordinate of each chart are actual and
bounded, not just a formally unconstrained terminal entry of the old jet table. -/
theorem principal_surface_strong (un : Local.Unary) (r : ℕ) : StrongUnitCharts 3 2 r := by
  intro A hA hd hb
  obtain ⟨K,B,H⟩ := (surface_unary_iff (r := r+1) (by omega)).mpr un A hA hd hb
  exact ⟨K,B,fun X hX => strong_cover_higher (H X hX) (Nat.lt_succ_self r)⟩

theorem strong_surface_unary_iff (hr : 0 < r) : StrongUnitCharts 3 2 r ↔ Local.Unary :=
  ⟨fun h => (surface_unary_iff hr).mp h.weak,fun un => principal_surface_strong un r⟩
end EAC.ResultI.Count.HP.Uniform.Generic14
end

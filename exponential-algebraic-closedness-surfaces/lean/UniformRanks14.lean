module
public import RegularFormula14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Geo SurfaceCount Generic14 SurfaceSigns Product14 Trace14 Capture14 VectorPivot14
variable {I α : Type} {N n r : ℕ} {b : Bool} {U : Set (α → ℂ)}
theorem y_le {v : α → ℝ} (ht : T b U v) : Form b U (fun a => |v a| ≤ 1) :=
  (((lt ht (c (-1))).neg).conj ((lt (c 1) ht).neg)).congr fun _ => by rw [abs_le];simp

theorem orig_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) (j : Fin 3) :
    SliceGraph b (fun x z => orig (f x) z j) := by
  intro α U x z y hx hz hy
  fin_cases j
  · exact hf hx hz hy
  · exact eq (hz 0) hy
  exact eq (hz 1) hy

theorem flipped_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) (j : Fin 3) :
    SliceGraph b (fun x z => flipped (f x) z j) := by
  intro α U x z y hx hz hy
  fin_cases j
  · exact eq (hz 1) hy
  · exact eq (hz 0) hy
  exact hf hx hz hy

theorem allowed_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) : Format b (allowed f) := by
  apply format_of
  intro α U x z hx hz
  exact vector_box_test (f := fun x => orig (f x)) (orig_form hf) hx hz

theorem bounded_slope_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) :
    Format b (fun x => {z | |delta 1 (f x) z| ≤ 1}) := by
  apply format_of
  intro α U x z hx hz
  exact plugValue (f := fun x => delta 1 (f x)) (deltaForm hf 1) hx hz (fun _ v => |v| ≤ 1) (y_le (fresh b U))

theorem invRel_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) (N : ℕ) :
    Rel b (invRel f N) := by
  intro α U p _ y hp _ hy
  let x (a : α) := p a ∘ Sum.inl
  let z (a : α) := xy (p a (.inr 0)) (y a)
  have hx : V b U x := fun i => hp (.inl i)
  have hz : V b U z := pair_terms (hp (.inr 0)) hy
  refine (evalFormat (allowed_form hf) hx hz).conj ((evalFormat (smoothFormat N hf) hx hz).conj
    ((evalFormat (bounded_slope_form hf) hx hz).neg.conj (hf hx hz (hp (.inr 1)))))

theorem inverse_sheets [Fintype I] (un : Tameness b) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph b f) (N : ℕ) :
    ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space 2 → ℝ, (∀ i, SliceGraph b (g i)) ∧
      ∀ x v y, invRel f N (Sum.elim x v) 0 y → ∃ i, g i x v = y := by
  have hp := fun {α : Type} {U : Set (α → ℂ)} {p : α → I ⊕ Fin 2 → ℝ} {s y : α → ℝ}
    (hx : V b U p) (hs : T b U s) (hy : T b U y) => invRel_form hf N hx hs hy
  obtain ⟨K,hK⟩ := parameter_bound un.scalar (R := invRel f N) hp
  obtain ⟨g,hg,cover⟩ := ranks K (R := invRel f N) hp
  refine ⟨K,fun i x v => g i (Sum.elim x v) 0,?_,fun x v y h => cover _ 0 (hK _ 0 (inv_empty f N _)) y h⟩
  intro i α U x v y hx hv hy
  apply hg i (x := fun a => Sum.elim (x a) (v a)) _ (c 0) hy
  rintro (j|k);exact hx j;exact hv k

theorem invDom_form {f g : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) (hg : SliceGraph b g)
    (N : ℕ) : Format b (invDom f g N) := by
  apply format_of
  intro α U x v hx hv
  apply plugValue hg hx hv (fun a y => invRel f N (Sum.elim (x a) (v a)) 0 y)
  apply invRel_form hf N (x := fun a => Sum.elim (x a.1) (v a.1)) _ (c 0) (fresh b U)
  rintro (j|k);exact w (hx j);exact w (hv k)


end EAC.ResultI.Count.HP.Uniform.Tame14
end

module
public import TameSmallBase14
public import TameInverse14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14 Capture14 Trace14
variable {I α : Type} {N r : ℕ} {U : Set (α → ℂ)}

def xy (x y : ℝ) : Space 2 := ![x,y]
def orig (f : Space 2 → ℝ) (z : Space 2) : Space 3 := ![f z,z 0,z 1]
def flipped (g : Space 2 → ℝ) (v : Space 2) : Space 3 := ![v 1,v 0,g v]
def allowed (f : (I → ℝ) → Space 2 → ℝ) (x : I → ℝ) := {z | inBox (orig (f x) z)}
def low (f : (I → ℝ) → Space 2 → ℝ) (N : ℕ) (x : I → ℝ) :=
  {z ∈ allowed f x | z ∈ smoothLocus N f x ∧ |delta 1 (f x) z| ≤ 1}
def badSet (f : (I → ℝ) → Space 2 → ℝ) (N : ℕ) (x : I → ℝ) :=
  {z ∈ allowed f x | z ∉ smoothLocus N f x}

theorem y_le {v : α → ℝ} (ht : T true U v) : Form true U (fun a => |v a| ≤ 1) :=
  (((lt ht (c (-1))).neg).conj ((lt (c 1) ht).neg)).congr fun _ => by rw [abs_le];simp

theorem orig_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (j : Fin 3) :
    SliceGraph true (fun x z => orig (f x) z j) := by
  intro α U x z y hx hz hy
  fin_cases j
  · exact hf hx hz hy
  · exact eq (hz 0) hy
  exact eq (hz 1) hy

theorem flipped_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (j : Fin 3) :
    SliceGraph true (fun x z => flipped (f x) z j) := by
  intro α U x z y hx hz hy
  fin_cases j
  · exact eq (hz 1) hy
  · exact eq (hz 0) hy
  exact hf hx hz hy

theorem allowed_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) : Format true (allowed f) := by
  apply format_of
  intro α U x z hx hz
  exact vector_box_test (f := fun x => orig (f x)) (orig_form hf) hx hz

theorem bounded_slope_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) :
    Format true (fun x => {z | |delta 1 (f x) z| ≤ 1}) := by
  apply format_of
  intro α U x z hx hz
  exact plugValue (f := fun x => delta 1 (f x)) (deltaForm hf 1) hx hz (fun _ v => |v| ≤ 1) (y_le (fresh true U))

theorem low_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (N : ℕ) :
    Format true (low f N) := (allowed_form hf).conj ((smooth_format N hf).conj (bounded_slope_form hf))

theorem badSet_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (N : ℕ) :
    Format true (badSet f N) := (allowed_form hf).conj (smooth_format N hf).neg

def invRel (f : (I → ℝ) → Space 2 → ℝ) (N : ℕ) (p : I ⊕ Fin 2 → ℝ) (_ y : ℝ) :=
  let x := p ∘ Sum.inl
  let z := xy (p (.inr 0)) y
  z ∈ allowed f x ∧ z ∈ smoothLocus N f x ∧ ¬ |delta 1 (f x) z| ≤ 1 ∧ f x z = p (.inr 1)

theorem invRel_form {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (N : ℕ) :
    Rel true (invRel f N) := by
  intro α U p _ y hp _ hy
  let x (a : α) := p a ∘ Sum.inl
  let z (a : α) := xy (p a (.inr 0)) (y a)
  have hx : V true U x := fun i => hp (.inl i)
  have hz : V true U z := pair_terms (hp (.inr 0)) hy
  refine (evalFormat (allowed_form hf) hx hz).conj ((evalFormat (smooth_format N hf) hx hz).conj
    ((evalFormat (bounded_slope_form hf) hx hz).neg.conj (hf hx hz (hp (.inr 1)))))

theorem inv_empty (f : (I → ℝ) → Space 2 → ℝ) (N : ℕ) (p : I ⊕ Fin 2 → ℝ) :
    interior {y | invRel f N p 0 y} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  let x := p ∘ Sum.inl
  let z := xy (p (.inr 0)) y
  have hh := interior_subset (s := {y | invRel f N p 0 y}) hy
  have he : (fun t => f x (Function.update z 1 t)) =ᶠ[𝓝 y] fun _ => p (.inr 1) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with t ht
    simpa only [z,xy,Trace14.update_fibre] using
      (interior_subset (s := {y | invRel f N p 0 y}) ht).2.2.2
  have zero : delta 1 (f x) z = 0 := he.deriv_eq.trans (deriv_const ..)
  apply hh.2.2.1
  change |delta 1 (f x) z| ≤ 1
  rw [zero];norm_num

theorem inverse_sheets [Fintype I] (un : Local.Unary) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (N : ℕ) :
    ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space 2 → ℝ, (∀ i, SliceGraph true (g i)) ∧
      ∀ x v y, invRel f N (Sum.elim x v) 0 y → ∃ i, g i x v = y := by
  have hp := fun {α : Type} {U : Set (α → ℂ)} {p : α → I ⊕ Fin 2 → ℝ} {s y : α → ℝ}
    (hx : V true U p) (hs : T true U s) (hy : T true U y) => invRel_form hf N hx hs hy
  obtain ⟨K,hK⟩ := parameter_bound (of_unary un) (R := invRel f N) hp
  obtain ⟨g,hg,cover⟩ := ranks K (R := invRel f N) hp
  refine ⟨K,fun i x v => g i (Sum.elim x v) 0,?_,fun x v y h => cover _ 0 (hK _ 0 (inv_empty f N _)) y h⟩
  intro i α U x v y hx hv hy
  apply hg i (x := fun a => Sum.elim (x a) (v a)) _ (c 0) hy
  rintro (j|k);exact hx j;exact hv k

def invDom (f g : (I → ℝ) → Space 2 → ℝ) (N : ℕ) (x : I → ℝ) :=
  {v | invRel f N (Sum.elim x v) 0 (g x v)}

theorem invDom_form {f g : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (hg : SliceGraph true g)
    (N : ℕ) : Format true (invDom f g N) := by
  apply format_of
  intro α U x v hx hv
  apply plugValue hg hx hv (fun a y => invRel f N (Sum.elim (x a) (v a)) 0 y)
  apply invRel_form hf N (x := fun a => Sum.elim (x a.1) (v a.1)) _ (c 0) (fresh true U)
  rintro (j|k);exact w (hx j);exact w (hv k)

end EAC.ResultI.Count.HP.Uniform.Generic14
end

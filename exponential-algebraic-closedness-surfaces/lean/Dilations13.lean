module
public import Atlas13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable {A : Set (Set (Space n))}

def portion (X : Set (Space n)) (H : ℝ) :=
  {z : Space n | inBox z ∧ ∃ x ∈ X, ∀ j, x j / H = z j}

def portions (A : Set (Set (Space n))) := {Z | ∃ X ∈ A, ∃ H, Z = portion X H}

theorem portions_false (ha : Family false A) : Family false (portions A) := by
  obtain ⟨J,inst,F,hf,h⟩ := ha
  let W := joint (parameters (Option J)) (vars n)
  have hz : V false W Prod.snd := fun j => .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have hp : V false W Prod.fst := fun j => .var (.inl ⟨_,⟨j,rfl⟩,rfl⟩)
  refine ⟨Option J,inferInstance,fun t => portion (F (t ∘ some)) (t none),?_,?_⟩
  · refine (box_form hz).conj ?_
    apply exV
    have hx := freshV false W n
    refine Form.conj ?_ (Form.all _ (fun j => eq (div (hx j) (old (hp none) n)) (old (hz j) n)))
    apply Form.subst_input hf id
      (fun a : ((Option J → ℝ) × Space n) × Point n => (a.1.1 ∘ some, Local.readV a.2))
    rintro _ (⟨_,⟨l,rfl⟩,rfl⟩|⟨_,⟨k,rfl⟩,rfl⟩)
    · exact old (hp (some l)) n
    exact hx k
  rintro _ ⟨X,hx,H,rfl⟩
  obtain ⟨t,rfl⟩ := h X hx
  exact ⟨fun i => Option.elim i H t,rfl⟩

theorem portions_dim (hd : ∀ X ∈ A, DimLE 1 X) : ∀ Z ∈ portions A, DimLE 1 Z := by
  rintro _ ⟨X,hx,H,rfl⟩ e
  have sub : portion X H ⊆ normalized H X := by
    rintro z ⟨hb,x,hx',he⟩
    refine ⟨hb,?_,?_⟩
    · intro h
      ext j
      simp [← he j,h]
    intro hn
    simpa [← funext he,hn] using hx'
  exact subset_empty_iff.mp ((interior_mono (image_mono sub)).trans
    (dim_normalized (hd _ hx) H e).le)

/-- Unconditional exact scaled powers, for the log-free language, at all real scales. -/
theorem scaled_semialgebraic (ha : Family false A) (hd : ∀ X ∈ A, DimLE 1 X) (w : ℕ) :
    ImageCharts 1 (order 1 w) A (powers (p := 1) (b := side 1 w)) := by
  have hb : ∀ Z ∈ portions A, ∀ z ∈ Z, inBox z := by
    rintro _ ⟨_,_,_,rfl⟩ z hz
    exact hz.1
  obtain ⟨K,B,hK⟩ := semialgebraic (r := order 1 w) (by unfold order;omega)
    (portions_false ha) (portions_dim hd) hb
  obtain ⟨C,hC⟩ := features_jet n 1 (side 1 w) (order 1 w) B
  let J := Fin K × Grid 1 C
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,fun X hx H => ?_⟩
  obtain ⟨g,hg,cov⟩ := hK _ ⟨X,hx,H,rfl⟩
  let v := fun i u (j : Features n 1 (side 1 w)) => monomial j.1 (g i u) j.2
  refine ⟨fun l => v (e.symm l).1 ∘ tile (e.symm l).2,
    fun l => small_chart (hC _ (hg (e.symm l).1)) _,?_⟩
  intro x hX hb'
  obtain ⟨i,u,hu,he⟩ := cov _ ⟨feature_box hb',x,hX,fun _ => rfl⟩
  obtain ⟨a,y,hy,eq⟩ := tiles_cover C hu
  refine ⟨e (i,a),y,hy,?_⟩
  simp only [e.symm_apply_apply,Function.comp_apply,v,eq,he]
  rfl

end EAC.ResultI.Count.HP.Uniform
end

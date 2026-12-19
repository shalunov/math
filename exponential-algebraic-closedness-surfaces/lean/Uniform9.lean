module
public import Remainder9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ} {A B : Set (Set (Space n))}

theorem inter_family (ha : Family true A) (hb : Family false B) :
    Family true (images A B (· ∩ ·)) := by
  obtain ⟨I,iI,F,G,hf,hg,h⟩ := paired ha hb
  refine ⟨I,iI,fun t => F t ∩ G t,Form.conj hf hg,?_⟩
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  obtain ⟨t,rfl,rfl⟩ := h _ hx _ hy
  exact ⟨t,rfl⟩

def residuals (A : Set (Set (Space n))) (p b : ℕ) :=
  {L | Lower p L ∧ ∃ Z ∈ A, ∃ C : Coeffs n p b, L = leftOver Z C}

def cores (A : Set (Set (Space n))) (i : Choice n p b) :=
  {T | ∃ Z ∈ A, ∃ C : Coeffs n p b, T = core Z (sheet C i.1 i.2)}

/-- Independent real slots for the original family and the full coefficient
array. In particular no finite length bound depends on the chosen array. -/
theorem uniform_families (ha : Family true A) (p b : ℕ) :
    Family true (residuals A p b) ∧ ∀ i : Choice n p b, Family true (cores A i) := by
  obtain ⟨J,iJ,F,hF,h⟩ := ha
  let I := J ⊕ (RowsOf p n × Box p b)
  let V := joint (parameters I) (vars n)
  let G := fun t : I → ℝ => F (t ∘ Sum.inl)
  let D : (I → ℝ) → Coeffs n p b := fun t s a => t (.inr (s,a))
  have hg : Pf G := by
    apply Form.subst_input hF id (fun z : (I → ℝ) × Space n => (z.1 ∘ Sum.inl,z.2))
    rintro _ (⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
    · exact .var (Or.inl ⟨_,⟨.inl j,rfl⟩,rfl⟩)
    exact .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have hu (i : Choice n p b) : Pf (fun t => core (G t) (sheet (D t) i.1 i.2)) := by
    apply core_form hg
    apply sheet_form (flag := true) (U := V) (c := fun z => D z.1) (x := Prod.snd)
    · exact fun j a => .var (Or.inl ⟨_,⟨.inr (j,a),rfl⟩,rfl⟩)
    exact fun j => .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  constructor
  · refine ⟨I,inferInstance,fun t => leftOver (G t) (D t),?_,?_⟩
    · exact Form.conj hg (Form.all _ (fun i => Form.neg (hu i)))
    rintro _ ⟨_,Z,hz,C,rfl⟩
    obtain ⟨t,rfl⟩ := h Z hz
    exact ⟨Sum.elim t (fun a => C a.1 a.2),rfl⟩
  intro i
  refine ⟨I,inferInstance,fun t => core (G t) (sheet (D t) i.1 i.2),hu i,?_⟩
  rintro _ ⟨Z,hz,C,rfl⟩
  obtain ⟨t,rfl⟩ := h Z hz
  exact ⟨Sum.elim t (fun a => C a.1 a.2),rfl⟩

theorem member_def (ha : Family true A) {Z : Set (Space n)} (hz : Z ∈ A) : Def Z := by
  obtain ⟨_,_,F,hF,h⟩ := ha
  obtain ⟨t,rfl⟩ := h _ hz
  exact fiber_def (F := F) hF t

/-- Refinement directly at the simultaneous polynomial cuts. Every
uncovered point is retained in one uniform lower-dimensional family. -/
theorem carrier_refinement (u : Unary) (ha : Family true A) (p : ℕ) (hb : 0 < b) :
    Refinement p A (carriers n p b) := by
  classical
  let B := images A (carriers n p b) (· ∩ ·)
  have hB : Family true B := inter_family ha (family_carriers ..)
  obtain ⟨hr,hc⟩ := uniform_families hB p b
  choose l hl using fun i => uniform_components u (hc i)
  let J := Σ i : Choice n p b, Fin (l i)
  let e := Fintype.equivFin J
  refine ⟨residuals B p b,1,Fintype.card J,hr,fun _ h => h.1,?_⟩
  rintro X hx Y hy
  let Z := X ∩ Y
  have hz : Z ∈ B := ⟨X,hx,Y,hy,rfl⟩
  obtain ⟨C,hC,rfl⟩ := hy
  have hd := lower_leftOver u hb hC (member_def hB hz) (show Z ⊆ carrier C from inter_subset_right)
  choose W hw hw' using fun i : Choice n p b => regular_cover
    (C := C) (Z := Z) (s := i.1) (r := i.2) (hl i _ ⟨Z,hz,C,rfl⟩)
  refine ⟨fun _ => leftOver Z C,fun j => W (e.symm j.2).1 (e.symm j.2).2,?_,?_,?_⟩
  · intro j
    have he := hw (e.symm j.2).1 (e.symm j.2).2
    exact ⟨he.1.trans inter_subset_left,he.2⟩
  · exact fun _ => ⟨⟨hd,Z,hz,C,rfl⟩,fun _ h => h.1.1⟩
  intro x h
  by_cases he : ∀ i : Choice n p b, x ∉ core Z (sheet C i.1 i.2)
  · exact Or.inl ⟨0,h,he⟩
  push Not at he
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hw' i x hi
  refine Or.inr ⟨(0,e ⟨i,j⟩),?_⟩
  have hhit (v : J) (ev : v = ⟨i,j⟩) : x ∈ W v.1 v.2 := by subst v; exact hj
  exact hhit _ (e.symm_apply_apply _)
end EAC.ResultI.Count.HP.Geo
end

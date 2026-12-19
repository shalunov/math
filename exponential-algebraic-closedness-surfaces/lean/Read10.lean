module
public import Frontier9
public import Mathlib.Analysis.Calculus.Monotone
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local
variable {α : Type} {U : Set (α → ℂ)} {t : α → ℝ} {z : α → ℂ} {f g : ℝ → ℂ}

/-- Definable total functions of one variable in the original log language. -/
def Read (f : ℝ → ℂ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃U : Set (α → ℂ)⦄ ⦃t : α → ℝ⦄ ⦃z : α → ℂ⦄,
    Term U t → Expr true U z → Pred U (fun a => f (t a) = z a)

def atom (p : Point 1) := p.1 0
theorem pick (U : Set (α → ℂ)) : Expr true (extra U 1) (fun a => atom a.2) :=
  .var (.inr ⟨.inl 0,rfl⟩)
theorem shift (hz : Expr true U z) (n : ℕ) :
    Expr true (extra U n) (fun a => z a.1) :=
  hz.subst_input id Prod.fst fun u hu => .var (.inl ⟨u,hu,rfl⟩)
theorem exC (P : α → ℂ → Prop)
    (h : Pred (extra U 1) (fun a => P a.1 (atom a.2))) :
    Pred U (fun a => ∃ c, P a c) := by
  apply (Form.ex h).congr
  exact fun _ => ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨x,h⟩ => ⟨(fun _ => x,0),h⟩⟩
theorem Read.use (hf : Read f) (ht : Term U t) (P : α → ℂ → Prop)
    (h : Pred (extra U 1) (fun a => P a.1 (atom a.2))) :
    Pred U (fun a => P a (f (t a))) := by
  apply (exC (fun a z => f (t a) = z ∧ P a z) ((hf (wc ht 1) (pick U)).conj h)).congr
  simp

theorem Read.const (c : ℂ) : Read (fun _ => c) := by intro α U t z ht hz; exact Form.eq (.const c) hz
theorem Read.op (hf : Read f) (hg : Read g) (op : ℂ → ℂ → ℂ)
    (h : ∀ {β : Type} {V : Set (β → ℂ)} {x y : β → ℂ}, Expr true V x →
      Expr true V y → Expr true V (fun a => op (x a) (y a))) :
    Read (fun t => op (f t) (g t)) := by
  intro α U t z ht hz
  apply hf.use ht (fun a x => op x (g (t a)) = z a)
  apply hg.use (wc ht 1) (fun a y => op (atom a.2) y = z a.1)
  exact Form.eq (h (shift (pick U) 1) (pick _)) (shift (shift hz 1) 1)

theorem Read.add (hf : Read f) (hg : Read g) : Read (f+g) := hf.op hg (·+·) Expr.add
theorem Read.mul (hf : Read f) (hg : Read g) : Read (f*g) := hf.op hg (·*·) Expr.mul
theorem Read.neg (hf : Read f) : Read (-f) := by
  simpa [show (fun _ : ℝ => (-1:ℂ)) = -(1 : ℝ → ℂ) from rfl] using (Read.const (-1)).mul hf
theorem Read.inv (hf : Read f) : Read (f⁻¹) := by
  have h := (Read.const 1).op hf (·/·) Expr.div
  simp only [one_div] at h; exact h

theorem Read.re (hf : Read f) : Read (fun t => ((f t).re : ℂ)) := by
  intro α U t z ht hz
  exact hf.use ht (fun a x => (x.re:ℂ) = z a) (Form.eq (pick U).re (shift hz 1))
theorem Read.im (hf : Read f) : Read (fun t => ((f t).im : ℂ)) := by
  simpa [Pi.mul_apply,Complex.mul_re] using (hf.mul (Read.const (-Complex.I))).re

def Simple (P : ℝ → Prop) := ∀ {α : Type} {U : Set (α → ℂ)} {t : α → ℝ},
  Term U t → Pred U (fun a => P (t a))
theorem Simple.binary {P : ℝ → Prop} (h : Simple P) : Binary (fun _ : Space 0 => P) :=
  fun _ ht => h ht
theorem Simple.finite (u : Unary) {P : ℝ → Prop} (h : Simple P)
    (he : interior {t | P t} = ∅) : {t | P t}.Finite :=
  fiber_finite (P := fun _ : Space 0 => P) u h.binary 0 he

/-- A definable predicate has a definite eventual truth value to the right. -/
theorem Simple.decideRight (u : Unary) {P : ℝ → Prop} (h : Simple P) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, P t) ∨ (∀ᶠ t in 𝓝[>] a, ¬P t) := by
  let B := {t | edge (fun _ : Space 0 => P) 0 t} \ {a}
  have hB : B.Finite := (edge_finite u h.binary 0).sdiff
  have ha : a ∈ Bᶜ := fun ha => ha.2 rfl
  obtain ⟨b,hab,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hB.isClosed.isOpen_compl.mem_nhds ha))
  have hh : Ioo a b ⊆ interior {t | P t} ∪ interior {t | ¬P t} := by
    intro t ht
    by_contra hn
    exact hsub ht ⟨.inr (.inr ⟨fun h => hn (.inl h),fun h => hn (.inr h)⟩),ht.1.ne'⟩
  have hd : Disjoint (interior {t | P t}) (interior {t | ¬P t}) :=
    disjoint_left.mpr fun _ h₁ h₂ => (interior_subset h₂) (interior_subset h₁)
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hd hh with he|he
  · exact .inl (mem_of_superset (Ioo_mem_nhdsGT hab) (he.trans interior_subset))
  exact .inr (mem_of_superset (Ioo_mem_nhdsGT hab) (he.trans interior_subset))
end EAC.ResultI.Count.HP.Path
end

module
public import PrincipalDef14
@[expose] public section
noncomputable section
open Set Function FirstOrder
namespace EAC.ResultI.Count.HP.Local.Real14
variable {α β : Type} {b : Bool} {U : Set (α→ℂ)}

def Inputs (U : Set (α→ℂ)) (σ : (β→ℝ)→α) := ∀ f∈U, DC (f ∘ σ)

theorem expr_real {f : α→ℂ} (h : Expr b U f) (σ : (β→ℝ)→α) (hu : Inputs U σ) :
    DC (f ∘ σ) := by
  induction h with
  | var h => exact hu _ h
  | const c => exact dc_const c
  | add _ _ a d => exact dc_add a d
  | mul _ _ a d => exact dc_mul a d
  | div _ _ a d => exact dc_div a d
  | re _ a => exact dc_real a
  | log _ _ a => exact dc_log a

abbrev RealSlots (n : ℕ) := (Fin n ⊕ Fin n) × Bool
def decode {n : ℕ} (v : RealSlots n → ℝ) : Point n :=
  (fun i => ⟨v (.inl i,false),v (.inl i,true)⟩,fun i => ⟨v (.inr i,false),v (.inr i,true)⟩)

theorem decode_onto (n : ℕ) : Function.Surjective (decode (n := n)) := by
  intro p
  refine ⟨fun j => if j.2 then (coords p j.1).im else (coords p j.1).re,?_⟩
  apply Prod.ext <;> funext i <;> exact Complex.eta _

/-- Structural translation for every quantified EAC principal-log formula,
with one quantifier over its finite tuple of pairs replaced by a genuine
finite projection in Mathlib's first-order real language. -/
theorem form_real {P : α→Prop} (h : Form b U P) (σ : (β→ℝ)→α) (hu : Inputs U σ) :
    DP (P ∘ σ) := by
  induction h generalizing β with
  | eq hf hg => exact dc_eq (expr_real hf σ hu) (expr_real hg σ hu)
  | lt hf hg => exact df_lt (expr_real hf σ hu).1 (expr_real hg σ hu).1
  | neg _ ih => exact dp_not (ih σ hu)
  | conj _ _ ih jh => exact dp_and (ih σ hu) (jh σ hu)
  | @ex α U n P h ih =>
    let s := fun w : β ⊕ RealSlots n → ℝ => (σ (w∘Sum.inl),decode (w∘Sum.inr))
    have hs : Inputs (extra U n) s := by
      rintro _ (⟨g,hg,rfl⟩|⟨j,rfl⟩)
      · exact dc_reindex (hu g hg) Sum.inl
      rcases j with i|i <;> exact ⟨df_input _,df_input _⟩
    have H := (ih s hs).exists_of_finite (α := β) (β := RealSlots n)
    apply dp_congr H
    intro v
    change (∃ u : RealSlots n→ℝ, P (σ v,decode u)) ↔ ∃ p, P (σ v,p)
    exact ⟨fun ⟨u,hu'⟩ => ⟨_,hu'⟩,fun ⟨p,hp⟩ => by
      obtain ⟨u,rfl⟩ := decode_onto n p;exact ⟨u,hp⟩⟩

/-- Binary project predicates really are first-order definable over finitely many
real parameters in the explicit reduct; this does not postulate definability. -/
theorem binary_real {m : ℕ} {P : Space m→ℝ→Prop} (h : Binary P) :
    DP (fun w : Option (Fin m)→ℝ => P (w∘some) (w none)) := by
  let U := {f : (Option (Fin m)→ℝ)→ℂ | ∃ j : Option (Fin m), f = fun v => (v j : ℂ)}
  have H := h (U := U) (x := fun v => v∘some) (t := fun v => v none)
    (fun i => Expr.var ⟨some i,rfl⟩) (Expr.var ⟨none,rfl⟩)
  apply form_real H id
  rintro _ ⟨j,rfl⟩
  exact ⟨df_input j,df_const 0⟩

/-- Only the last-coordinate consequence of ordinary cell decomposition is needed:
each of finitely many cells has pointlike or open last-coordinate fibers. -/
def VerticalCells : Prop := ∀ (m : ℕ) (P : (Option (Fin m)→ℝ)→Prop), DP P →
    ∃ K : ℕ, ∃ S : Fin K→Space m→Set ℝ,
    (∀ x t, P (Option.elim' t x) ↔ ∃i, t∈S i x) ∧
    ∀ i x, (S i x).Subsingleton ∨ IsOpen (S i x)

theorem unary_of_real_cells (hc : VerticalCells) : Unary := by
  intro m P hp
  obtain ⟨K,S,hS,hc⟩ := hc m _ (binary_real hp)
  have he (x : Space m) (t : ℝ) : P x t ↔ ∃ i, t∈S i x := hS x t
  refine ⟨K,fun x hx => ?_⟩
  have h (i : Fin K) : Size (fun t => t∈S i x) 1 := by
    rcases hc i x with h|h
    · exact Size.singleton (fun _ _ hy hz => h hy hz)
    have hs : S i x ⊆ {t | P x t} := fun t ht => (he _ _).mpr ⟨i,ht⟩
    have empty := interior_maximal hs h
    rw [hx] at empty
    exact Size.singleton (fun t _ ht _ => (empty ht).elim)
  simpa using Size.cover (fun (i : Fin K) t => t∈S i x) (fun t ht => (he x t).mp ht) h

end EAC.ResultI.Count.HP.Local.Real14
end

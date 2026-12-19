module
public import PolynomialCover
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count
variable {α β : Type} {b b' : Bool} {U : Set (α → ℂ)} {V : Set (β → ℂ)}

theorem Expr.subst_input {f : α → ℂ} (h : Expr b U f) (e : b = true → b' = true)
    (k : β → α) (hk : ∀ u ∈ U, Expr b' V (fun x => u (k x))) :
    Expr b' V (fun x => f (k x)) := by
  induction h with
  | var h => exact hk _ h
  | const c => exact .const _
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | div _ _ hf hg => exact hf.div hg
  | re _ hf => exact hf.re
  | log eq _ hf => exact .log (e eq) hf

theorem Form.subst_input {P : α → Prop} (h : Form b U P) (e : b = true → b' = true)
    (k : β → α) (hk : ∀ u ∈ U, Expr b' V (fun x => u (k x))) :
    Form b' V (fun x => P (k x)) := by
  induction h generalizing β with
  | eq f g => exact .eq (f.subst_input e k hk) (g.subst_input e k hk)
  | lt f g => exact .lt (f.subst_input e k hk) (g.subst_input e k hk)
  | neg _ ih => exact .neg (ih k hk)
  | conj _ _ ih ig => exact .conj (ih k hk) (ig k hk)
  | @ex α W n P _ ih =>
    apply Form.ex (P := fun x => P (k x.1,x.2))
    apply ih
    rintro _ (⟨u,hu,rfl⟩|⟨j,rfl⟩)
    · exact (hk u hu).subst_input id Prod.fst (fun v hv => .var (Or.inl ⟨v,hv,rfl⟩))
    · exact .var (Or.inr ⟨j,rfl⟩)

theorem Form.congr {P Q : α → Prop} (h : Form b U P) (he : ∀ x, P x ↔ Q x) : Form b U Q :=
  (funext fun x => propext (he x) : P = Q) ▸ h

namespace HP

abbrev Output (J : Type) := J → J → ℂ
def vars (n : ℕ) : Set (Space n → ℂ) := {f | ∃ i, f = fun x => (x i : ℂ)}
def joint {B C : Type} (V : Set (B → ℂ)) (W : Set (C → ℂ)) : Set (B × C → ℂ) :=
  {f | (∃ v ∈ V, f = fun x => v x.1) ∨ ∃ w ∈ W, f = fun x => w x.2}
def labelVars (J : Type) : Set (Output J → ℂ) := {f | ∃ i j, f = fun x => x i j}

def DefinedOn {B : Type} (b : Bool) (V : Set (B → ℂ)) {p : ℕ}
    (f : Space p → B) (S : Set (Space p)) :=
  Form b (joint (vars p) V) (fun z => z.1 ∈ S ∧ f z.1 = z.2)

def timeVars {B : Type} (V : Set (B → ℂ)) : Set (ℝ × B → ℂ) :=
  {f | f = (fun p => (p.1 : ℂ)) ∨ ∃ v ∈ V, f = fun p => v p.2}

theorem unit_time {B : Type} (V : Set (B → ℂ)) (b : Bool) :
    Form b (timeVars V) (fun z => z.1 ∈ Icc (0:ℝ) 1) := by
  have t : Expr b (timeVars V) (fun z => (z.1:ℂ)) := .var (.inl rfl)
  apply ((Form.lt t (.const 0)).neg.conj (Form.lt (.const 1) t).neg).congr
  intro z
  simp [mem_Icc]

theorem on_segment {p : ℕ} {B : Type} {S : Set (Space p)} {f : Space p → B}
    {V : Set (B → ℂ)} (h : DefinedOn b V f S) {x y : Space p}
    (ht : MapsTo (mix x y) (Icc (0:ℝ) 1) S) :
    intervalGraph b V (fun t => f (mix x y t)) := by
  have hh : Form b (timeVars V) (fun z => mix x y z.1 ∈ S ∧ f (mix x y z.1) = z.2) := by
    apply Form.subst_input h id (fun z : ℝ × B => (mix x y z.1,z.2))
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨v,hv,rfl⟩)
    · have t : Expr b (timeVars V) (fun z => (z.1:ℂ)) := .var (.inl rfl)
      simpa only [mix,Complex.ofReal_add,Complex.ofReal_mul] using
        (Expr.const (↑(x i):ℂ)).add (t.mul (.const (↑(y i - x i):ℂ)))
    · exact .var (Or.inr ⟨v,hv,rfl⟩)
  apply ((unit_time V b).conj hh).congr
  exact fun z => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht h.1,h.2⟩⟩

end HP
end EAC.ResultI.Count
end

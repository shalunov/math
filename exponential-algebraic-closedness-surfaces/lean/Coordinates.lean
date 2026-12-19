module
public import Frontier7
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {α β : Type} {U : Set (α → ℂ)} {V : Set (β → ℂ)} {m n : ℕ}

abbrev Pred (U : Set (α → ℂ)) (P : α → Prop) := Form true U P
abbrev Term (U : Set (α → ℂ)) (t : α → ℝ) := Expr true U (fun a => (t a : ℂ))
def Tuple (U : Set (α → ℂ)) (x : α → Space n) := ∀ i, Term U (fun a => x a i)
def Def (S : Set (Space n)) := Form true (vars n) (fun x => x ∈ S)
def Binary (P : Space n → ℝ → Prop) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → Space n} {t : α → ℝ},
    Tuple U x → Term U t → Pred U (fun a => P (x a) (t a))

theorem at_tuple {S : Set (Space n)} (h : Def S) {x : α → Space n} (hx : Tuple U x) :
    Pred U (fun a => x a ∈ S) :=
  Form.subst_input h id x (by rintro _ ⟨i,rfl⟩; exact hx i)

theorem identity (n : ℕ) : Tuple (vars n) (fun x => x) := fun i => .var ⟨i,rfl⟩

theorem wc {x : α → ℝ} (h : Term U x) (m : ℕ) :
    Term (extra U m) (fun a => x a.1) :=
  h.subst_input id Prod.fst fun u hu => .var (Or.inl ⟨u,hu,rfl⟩)

theorem wv {x : α → Space n} (h : Tuple U x) (m : ℕ) :
    Tuple (extra U m) (fun a => x a.1) := fun i => wc (h i) m

theorem wp {P : α → Prop} (h : Pred U P) (m : ℕ) :
    Pred (extra U m) (fun a => P a.1) :=
  h.subst_input id Prod.fst fun u hu => .var (Or.inl ⟨u,hu,rfl⟩)

def readV (p : Point n) : Space n := fun i => (p.1 i).re

theorem read_tuple (U : Set (α → ℂ)) (n : ℕ) :
    Tuple (extra U n) (fun a => readV a.2) :=
  fun i => .re (.var (Or.inr ⟨.inl i,rfl⟩))

theorem exV (P : α → Space n → Prop)
    (h : Pred (extra U n) (fun a => P a.1 (readV a.2))) :
    Pred U (fun a => ∃ x, P a x) := by
  apply (Form.ex h).congr
  exact fun _ => ⟨fun ⟨p,hp⟩ => ⟨_,hp⟩,fun ⟨x,hx⟩ => ⟨(fun i => (x i:ℂ),0),hx⟩⟩

theorem exR (P : α → ℝ → Prop)
    (h : Pred (extra U 1) (fun a => P a.1 (readV a.2 0))) :
    Pred U (fun a => ∃ x, P a x) := by
  apply (exV (fun a x => P a (x 0)) h).congr
  exact fun _ => ⟨fun ⟨_,hx⟩ => ⟨_,hx⟩,fun ⟨x,hx⟩ => ⟨fun _ => x,hx⟩⟩

theorem allR (P : α → ℝ → Prop)
    (h : Pred (extra U 1) (fun a => P a.1 (readV a.2 0))) :
    Pred U (fun a => ∀ x, P a x) :=
  (exR (fun a x => ¬P a x) h.neg).neg.congr fun _ => not_exists_not

theorem allV (P : α → Space n → Prop)
    (h : Pred (extra U n) (fun a => P a.1 (readV a.2))) :
    Pred U (fun a => ∀ x, P a x) :=
  (exV (fun a x => ¬P a x) h.neg).neg.congr fun _ => not_exists_not

theorem impl {P Q : α → Prop} (hp : Pred U P) (hq : Pred U Q) :
    Pred U (fun a => P a → Q a) := (hp.conj hq.neg).neg.congr fun _ => by tauto

theorem lit (c : ℝ) : Term U (fun _ => c) := .const _
theorem lt {f g : α → ℝ} (hf : Term U f) (hg : Term U g) :
    Pred U (fun a => f a < g a) := Form.lt hf hg
theorem eq {f g : α → ℝ} (hf : Term U f) (hg : Term U g) :
    Pred U (fun a => f a = g a) := (Form.eq hf hg).congr fun _ => Complex.ofReal_inj

theorem same {x y : α → Space n} (hx : Tuple U x) (hy : Tuple U y) :
    Pred U (fun a => x a = y a) := by
  simp_rw [funext_iff]
  exact Form.all _ fun i => eq (hx i) (hy i)

def put (t : ℝ) (x : Space n) : Space (n+1) := Fin.cons t x

theorem tup_put {x : α → Space n} {t : α → ℝ} (ht : Term U t) (hx : Tuple U x) :
    Tuple U (fun a => put (t a) (x a)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [put,Fin.cons_zero] using ht
  | succ i => simpa only [put,Fin.cons_succ] using hx i

theorem proj {x : α → Space n} (hx : Tuple U x) (s : Fin m → Fin n) :
    Tuple U (fun a => x a ∘ s) := fun i => hx (s i)

theorem fixed {x : Space n} : Tuple U (fun _ => x) := fun _ => lit _

theorem binary_put {S : Set (Space (n+1))} (h : Def S) :
    Binary (fun x t => put t x ∈ S) := fun hx ht => at_tuple h (tup_put ht hx)

end EAC.ResultI.Count.HP.Local
end

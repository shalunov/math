import Directed.PortableIndex
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

variable {I : Type u} {t₀ : I → Real M} {u₁ v₁ w₁ z₁ : I → Fn M}
variable {Y₀ X₀ : I → Real M}

def SI (t : I → Real M) (a : I → Fn M) :=
  (∀ x, Computes (bit (t x)) (a x)) ∧ ∃ e, ∀ x, Implements (t x) e (a x)

namespace SI

theorem stable (h : Effective f) : SI t₀ (fun _ => f) :=
  let ⟨a,b⟩ := null_compile (h (Null M))
  ⟨fun _ => h _,a,fun _ => b _⟩

theorem input (t : I → Real M) : SI t (fun x => bit (t x)) :=
  ⟨fun _ => Computes.self (bitIn _),Finite.ask M,fun _ => exact_base (rule_ask _)⟩

theorem idn : SI t₀ (fun _ i => i) := stable (fun _ => ident)

theorem num (i : N M) : SI t₀ (fun _ _ => i) := stable (fun _ => kon i)

theorem congr (h : SI t₀ u₁) (e : ∀ x i, u₁ x i = v₁ x i) : SI t₀ v₁ :=
  funext (fun x => funext (e x)) ▸ h

theorem pair (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => cp (u₁ x i) (v₁ x i)) := by
  obtain ⟨r,e,p⟩ := h
  obtain ⟨s,j,q⟩ := d
  exact ⟨fun x => (r x).pair (s x),Finite.pair e j,fun x => exact_pair (p x) (q x)⟩

theorem ap (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => u₁ x (v₁ x i)) := by
  obtain ⟨r,e,p⟩ := h
  obtain ⟨s,j,q⟩ := d
  exact ⟨fun x => (r x).ap (s x),Finite.comp e j,fun x => fixed_comp (p x) (q x)⟩

theorem left (h : SI t₀ u₁) : SI t₀ (fun x i => lo (u₁ x i)) :=
  (stable (f:=lo) (fun _ => ident.left)).ap h

theorem right (h : SI t₀ u₁) : SI t₀ (fun x i => hi (u₁ x i)) :=
  (stable (f:=hi) (fun _ => ident.right)).ap h

theorem succ (h : SI t₀ u₁) : SI t₀ (fun x i => S (u₁ x i)) :=
  (stable (f:=S) (fun _ => ident.succ)).ap h

theorem ifz (h : SI t₀ u₁) (d : SI t₀ v₁) (b : SI t₀ w₁) :
    SI t₀ (fun x i => if u₁ x i = 0 then v₁ x i else w₁ x i) := by
  obtain ⟨r,e,p⟩ := h
  obtain ⟨s,j,q⟩ := d
  obtain ⟨t,k,w⟩ := b
  exact ⟨fun x => (r x).ifz (s x) (t x),Finite.branch e j k,
    fun x => exact_branch (p x) (q x) (w x)⟩

theorem prim (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x => recValue (u₁ x) (v₁ x)) := by
  obtain ⟨r,e,p⟩ := h
  obtain ⟨s,j,q⟩ := d
  exact ⟨fun x => (r x).prim (s x),prec e j,
    fun x => exact_rec (p x) (q x) ((r x).prim (s x)).1 (s x).1⟩

theorem loop {g : I → N M → N M → N M → N M}
    (h : SI t₀ u₁) (d : SI t₀ v₁)
    (w : SI t₀ (fun x i => g x (lo i) (lo (hi i)) (hi (hi i)))) :
    SI t₀ (fun x i => iter (v₁ x i) (g x i) (u₁ x i)) := by
  apply ((d.prim w).ap (idn.pair h)).congr
  intro x i
  simp only [recValue,lo_cp,hi_cp]

theorem binary {op : N M → N M → N M} (h : SI t₀ u₁) (d : SI t₀ v₁)
    (w : Effective (fun i => op (lo i) (hi i))) :
    SI t₀ (fun x i => op (u₁ x i) (v₁ x i)) :=
  ((stable w).ap (h.pair d)).congr (by intro x i;simp only [lo_cp,hi_cp])

end SI

end Product

end Directed

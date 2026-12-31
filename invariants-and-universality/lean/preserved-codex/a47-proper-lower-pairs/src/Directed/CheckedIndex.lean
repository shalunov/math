import Directed.SameIndex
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

variable {P₁ Q₁ : I → N M → Prop}

def SC (t : I → Real M) (p : I → N M → Prop) :=
  SI t (fun x i => codeOf M (p x i))

namespace SI

theorem add (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => plus (u₁ x i) (v₁ x i)) :=
  h.binary d (fun _ => ident.left.add ident.right)

theorem cut (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => IU823FO.cut (u₁ x i) (v₁ x i)) :=
  h.binary d (fun _ => ident.left.cut ident.right)

theorem mul (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => times (u₁ x i) (v₁ x i)) :=
  h.binary d (fun _ => factorPC ident.left ident.right)

theorem shift (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => stretch (u₁ x i) (v₁ x i)) :=
  h.binary d (fun _ => shiftPC ident.left ident.right)

theorem eq (h : SI t₀ u₁) (d : SI t₀ v₁) : SC t₀ (fun x i => u₁ x i = v₁ x i) :=
  h.binary (op:=fun a b => codeOf M (a = b)) d (fun _ => Check.eq ident.left ident.right)

theorem le (h : SI t₀ u₁) (d : SI t₀ v₁) : SC t₀ (fun x i => u₁ x i ≤ v₁ x i) :=
  h.binary (op:=fun a b => codeOf M (a ≤ b)) d (fun _ => Check.le ident.left ident.right)

theorem lt (h : SI t₀ u₁) (d : SI t₀ v₁) : SC t₀ (fun x i => u₁ x i < v₁ x i) :=
  h.binary (op:=fun a b => codeOf M (a < b)) d (fun _ => Check.lt ident.left ident.right)

theorem ranks (h : SI t₀ (fun x => bit (X₀ x))) (d : SI t₀ u₁) :
    SI t₀ (fun x i => rank (X₀ x) (u₁ x i)) :=
  let e := idn (t₀:=t₀) |>.right.right
  loop (g:=fun x _ => appendBit (X₀ x)) d (num 0)
    ((h.ap idn.right.left).ifz (e.add e) (e.add e).succ)

end SI

namespace SC

theorem choose (a : SC t₀ P₁) (h : SI t₀ u₁) (d : SI t₀ v₁) :
    SI t₀ (fun x i => if P₁ x i then u₁ x i else v₁ x i) := by
  apply (SI.ifz a h d).congr
  intro x i
  simp only [zero_test]

theorem both (a : SC t₀ P₁) (b : SC t₀ Q₁) :
    SC t₀ (fun x i => P₁ x i ∧ Q₁ x i) := by
  apply (a.choose b (SI.num 1)).congr
  intro x i
  by_cases v : P₁ x i <;> simp [codeOf,v]

theorem select {E : I → N M → N M → Prop}
    (a : SC t₀ (fun x i => E x (lo i) (hi i))) (w : ∀ x i, ∃ j, E x i j) :
    ∃ f, SI t₀ f ∧ ∀ x i, E x i (f x i) := by
  have p (x : I) (i : N M) : Machine.Smallest (E x i) (minim (E x i)) := by
    have d : Check (bit (t₀ x)) (fun j => E x (lo j) (hi j)) := a.1 x
    have h : Check (bit (t₀ x)) (E x i) := by
      simpa only [lo_cp,hi_cp] using d.pre ((kon i).pair ident)
    exact min_spec h.localPred (w x i)
  let f := fun x i => minim (E x i)
  have y (x : I) (i : N M) :
      codeOf M (E x (lo (cp i (f x i))) (hi (cp i (f x i)))) = 0 ∧
      ∀ j, j < f x i → codeOf M (E x (lo (cp i j)) (hi (cp i j))) ≠ 0 := by
    simp only [lo_cp,hi_cp,ne_eq,zero_test]
    exact p x i
  obtain ⟨r,e,d⟩ := a
  exact ⟨f,⟨fun x => Computes.search (r x) (y x),Finite.search e,
    fun x => exact_search (d x) (y x)⟩,fun x i => (p x i).1⟩

end SC

end Product

end Directed

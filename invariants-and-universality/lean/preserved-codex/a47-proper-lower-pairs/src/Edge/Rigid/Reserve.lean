import Edge.Rigid.Count
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

variable {D₀ : N M → Prop} {E₀ : Real M → Prop}

theorem cover_count {L : N M → Real M} (a : LocalPred M D₀) (c : Card D₀ d)
    (u : ∀ {Γ : Type u} {A : Ctx M Γ} {p : Γ → N M}, Num A p → RV A (fun t => L (p t)))
    (inj : ∀ x y, D₀ x → D₀ y → Agree (L x) (L y) t → x = y)
    (b : ∀ x, D₀ x → ∀ X, Agree (L x) X t → E₀ X) (z : Thin E₀ k) :
    pow k*d ≤ pow t := by
  let V := fun X => ∃ i, D₀ i ∧ Agree (L i) X t
  have r : Region M V := by
    intro Γ A X x
    let i := Num.norm (IU823FO.V.last A)
    exact D.exN ((a i).and (agreeD (u i) x.up (Num.const _)))
  have l : Local t V := by
    rintro X Y h ⟨i,p,q⟩
    exact ⟨i,p,fun j v => (q j v).trans (h j v)⟩
  have p := clopen_price r l (z.sub fun X ⟨i,f,g⟩ => b i f X g)
  have g : d ≤ IU821FO.size V t := by
    apply c.le (size_card r t) (f:=fun i => Cyl (L i) t)
      (graph_exists (cylD (u (Num.norm (IU823FO.V.root M))) (Num.const _)))
    · exact fun i h => ⟨L i,rfl,i,h,same _ _⟩
    intro i j w y e
    exact inj i j w y (agreeCyl (by rw [e];exact own _ _))
  rw [←mul_eq,power_left]
  exact ll (stretch_mono _ g) p

namespace Tickets
variable (U : Tickets n)
def rep (x i : N M) := sample (binaryWord U.depth (ticket n U.depth x i))

theorem repD (x : Num A p) (i : Num A p') : RV A (fun t => U.rep (p t) (p' t)) :=
  sampleD (binaryWordD _ (ticketD _ _ x i))

theorem at_rep (v : 0 < n) (a : x < n) (b : i < U.width)
    (e : Agree (U.rep x i) X U.depth) :
    Cubical.rank X U.depth = ticket n U.depth x i ∧ Directed.Product.part X n = x := by
  have f := ticket_fits v U.fits x b
  obtain ⟨⟨Y,r⟩,h⟩ := binary_spec (f.bound a)
  have q : Agree Y (U.rep x i) U.depth := agreeCyl (by rw [←r];exact sample_mem _)
  have s : Cubical.rank X U.depth = ticket n U.depth x i := by
    rw [←h,r,cyl_eq q,cyl_eq e,Cubical.number_cyl]
  exact ⟨s,part_spec v (s.symm ▸ f)⟩

theorem distinct (v : 0 < n) (a : x < n) (c : y < n) (b : i < U.width) (z : j < U.width)
    (e : Agree (U.rep x i) (U.rep y j) U.depth) : x = y ∧ i = j := by
  obtain ⟨p,h⟩ := U.at_rep v a b e
  obtain ⟨q,g⟩ := U.at_rep v c z (same _ _)
  have w := h.symm.trans g
  subst y
  exact ⟨rfl,cancel (p.symm.trans q)⟩
end Tickets
end Edge.Rigid

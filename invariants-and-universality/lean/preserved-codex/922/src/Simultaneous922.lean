import History922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


open Numerical Numerical.Stage
open TypicalConstantSelection (LightfaceDelta11 FieldInvariant Hyperarithmetic)

def Supports (A : Set W) :=
  ∀ P : Set (W × X), LightfaceDelta11 P →
    FieldInvariant TypicalConstantSelection.F P → large P →
    ∃ y, Hyperarithmetic y ∧ ∀ w ∈ A, (w,y) ∈ P

theorem simultaneous_roster :
    ∃ (J : Set ℕ) (L : ℕ → Q) (t : ℕ × S → Prop), coIndex J t ∧
      (∀ j ∈ J, GraphCode j (tags (L j))) ∧ Chain L ∧ (∀ j, Condition (L j)) ∧
      Supports (C J L) := by
  obtain ⟨R⟩ := ranking reqHigh
  obtain ⟨D⟩ := ranking (high_solves R)
  obtain ⟨t,ht⟩ := roster_code D
  obtain ⟨L,hg,hc,hl,h⟩ := roster_family D
  refine ⟨_,L,t,ht,hg,hc,hl,?_⟩
  intro P he hf hp
  obtain ⟨i,hi,e⟩ := (coverage P).mp ⟨he,hf,hp⟩
  obtain ⟨n,hn,y,hy,hu⟩ := h i hi
  refine ⟨y,hy,?_⟩
  intro w hw
  obtain ⟨x,hx,g⟩ := saturation.mp (hw n hn)
  change y ∈ Prod.mk w ⁻¹' P
  rw [hf _ _ ((F_window _ _).mp g),← e]
  exact hu x hx

theorem simultaneous_domain :
    ∃ (A : Set W) (B : Set X) (q : Q), analytic A ∧
      (∀ x y, F x y → x ∈ A → y ∈ A) ∧ Condition q ∧ Ext q ⊆ A ∧
      proj '' B = A ∧ rc B ∧
      delta (E B).r ∧ MeasurableSet {p : X × X | (E B).r p.1 p.2} ∧
      (∀ x y, (E B).r x y → x ∈ B → y ∈ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, (E B).r x y ↔ F (proj x) (proj y)) ∧
      (∀ x ∉ B, ∀ y, (E B).r x y ↔ x = y) ∧
      ¬Smooth (Setoid.comap (fun x : B => x.val) (E B)) ∧ ¬Smooth (E B) ∧
      Supports A := by
  obtain ⟨J,L,t,h,hg,hc,hl,u⟩ := simultaneous_roster
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n⟩ := domain_structure h hg hc hl
  exact ⟨C J L,N t,lower L,a,b,c,d,e,f,g,i,j,k,l,m,n,u⟩

end IU922

import Ordinary922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


theorem simultaneous_with_witnesses :
    ∃ (J : Set ℕ) (L : ℕ → Q) (t : ℕ × S → Prop),
      coIndex J t ∧ (∀ j ∈ J, GraphCode j (tags (L j))) ∧
      Chain L ∧ (∀ j, Condition (L j)) ∧ Supports (C J L) ∧
      analytic (C J L) ∧ (∀ x y, F x y → x ∈ C J L → y ∈ C J L) ∧
      Condition (lower L) ∧ Ext (lower L) ⊆ C J L ∧
      proj '' N t = C J L ∧ rc (N t) ∧
      delta (E (N t)).r ∧ MeasurableSet {p : X × X | (E (N t)).r p.1 p.2} ∧
      (∀ x y, (E (N t)).r x y → x ∈ N t → y ∈ N t) ∧
      (∀ x ∈ N t, ∀ y ∈ N t, (E (N t)).r x y ↔ F (proj x) (proj y)) ∧
      (∀ x ∉ N t, ∀ y, (E (N t)).r x y ↔ x = y) ∧
      ¬Smooth (Setoid.comap (fun x : N t => x.val) (E (N t))) ∧ ¬Smooth (E (N t)) ∧
      ∀ P : X → X → Prop, delta P →
        (∀ x y, (E (N t)).r x y → P x = P y) → good P →
        ∃ (s : X → X) (a : X), delta (fun x y => s x = y) ∧ Measurable s ∧
          TypicalConstantSelection.Hyperarithmetic a ∧ (∀ x, P x (s x)) ∧
          (∀ x y, (E (N t)).r x y → s x = s y) ∧ ∀ x ∈ N t, s x = a := by
  obtain ⟨J,L,t,h,g,hc,hl,u⟩ := simultaneous_roster
  obtain ⟨a,b,c,d,e,f,v,w,i,j,k,m,n⟩ := domain_structure h g hc hl
  refine ⟨J,L,t,h,g,hc,hl,u,a,b,c,d,e,f,v,w,i,j,k,m,n,?_⟩
  intro P hp hi hg
  obtain ⟨y,hy,py⟩ := constant_selections h g u P hp hi hg
  obtain ⟨s,hs,ps⟩ := RealTests.ordinary_selector hp hg
  have r := paste_delta f (point_delta hy) hs
  exact ⟨paste (N t) y s,y,r,measurable_selector r,hy,paste_spec py ps⟩

theorem simultaneous_effective_uniformization : Brief922.goal := by
  obtain ⟨_,_,t,_,_,_,_,_,_,_,_,_,_,f,v,_,i,_,_,m,n,h⟩ := simultaneous_with_witnesses
  refine ⟨E (N t),N t,v,n,f,i,m,?_⟩
  intro P hp hi hg
  obtain ⟨s,y,hs,_,_,ps,inv,c⟩ := h P hp hi hg
  exact ⟨s,hs,ps,inv,y,c⟩

end IU922

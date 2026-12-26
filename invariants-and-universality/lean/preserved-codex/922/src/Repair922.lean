import Lift922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open TypicalConstantSelection (Projection fieldRead FieldInvariant LightfaceDelta11)

theorem constant_fallback {b : Bool} :
    Both (fun x => b = true ∨ last x = probe 0) := by
  have h : Ar (fun r (_ : ℕ) => b = true ∨ last (data r) = probe 0) := by
    apply (Ar.eq (const b) (const true)).disj
    simp only [funext_iff]
    exact Ar.all ((((tape_fn 0).map pr.to_comp).eq (.lift (const 0))).sub snd)
  exact ⟨A.ar h,A.ar h.neg⟩

theorem both_if {p q r : X → Prop} (a : Both p) (b : Both q) (c : Both r) :
    Both (fun x => (p x ∧ q x) ∨ (¬p x ∧ r x)) := by
  have d := d_or (d_and (P := fun x _ => p x) (R := fun x _ => q x)
    ⟨simple_an a.1,simple_an a.2⟩ ⟨simple_an b.1,simple_an b.2⟩)
    (d_and (P := fun x _ => ¬p x) (R := fun x _ => r x)
      (d_not ⟨simple_an a.1,simple_an a.2⟩) ⟨simple_an c.1,simple_an c.2⟩)
  exact ⟨an_simple d.1,an_simple d.2⟩

def backup (b : Bool) := {y : X | b = true ∨ y = probe 0}

theorem repair {B : Set W} (hc : analytic B) {Z : Set (W × X)}
    (hz : LightfaceDelta11 Z) (hi : FieldInvariant TypicalConstantSelection.F Z)
    (T : Set X → Prop) (hb : analytic {w | ¬T (Prod.mk w ⁻¹' Z)})
    (h : ∀ w ∈ B, T (Prod.mk w ⁻¹' Z))
    (b : Bool) (u : T (backup b))
    (g : ∀ V : Set (W × X), (∀ w, T (Prod.mk w ⁻¹' V)) → large V) :
    ∃ V : Set (W × X), LightfaceDelta11 V ∧ FieldInvariant TypicalConstantSelection.F V ∧
      large V ∧ ∀ w ∈ B, Prod.mk w ⁻¹' V = Prod.mk w ⁻¹' Z := by
  classical
  obtain ⟨c,l,m,n,d⟩ := invariant_separator ar_first (input_simple hc) (input_simple hb)
    (fun x e k => k (h _ e)) (fun x y r j => by
      change ¬T (Prod.mk (first y) ⁻¹' Z)
      rw [← hi _ _ ((F_window _ _).mp r)]
      exact j)
  let a := fun w => c (prod w (probe 0))
  have ai (x y) (r : F x y) : a x ↔ a y := by
    have s : F (first (prod x (probe 0))) (first (prod y (probe 0))) := by
      rw [first_prod,first_prod]
      exact r
    exact ⟨d _ _ s.symm,d _ _ s⟩
  let V := {p : W × X | (a p.1 ∧ p ∈ Z) ∨ (¬a p.1 ∧ p.2 ∈ backup b)}
  have vf (w) : Prod.mk w ⁻¹' V = if a w then Prod.mk w ⁻¹' Z else backup b := by
    ext y
    by_cases e : a w <;> simp [V,e]
  refine ⟨V,?_,?_,g V ?_,?_⟩
  · have p := both_light (both_if l (q := fun x => (first x,last x) ∈ Z)
      ⟨field_simple hz.1,field_simple hz.2⟩ (constant_fallback (b := b)))
    have e (w : W) (y : X) : c (prod w y) ↔ a w := by
      have s : F (first (prod w y)) (first (prod w (probe 0))) := by
        rw [first_prod,first_prod]; exact F.refl _
      exact ⟨d _ _ s.symm,d _ _ s⟩
    simpa only [e,first_prod,last_prod,Prod.mk.eta,V,backup,Set.mem_ofPred_eq] using p
  · intro x y r
    rw [vf,vf,hi _ _ r]
    simp only [ai x y ((F_window _ _).mpr r)]
  · intro w
    rw [vf]
    split
    · rename_i e
      exact of_not_not fun j => n (prod w (probe 0)) (by
        change ¬T (Prod.mk (first (prod w (probe 0))) ⁻¹' Z)
        rw [first_prod]; exact j) e
    exact u
  intro w hw
  have e : a w := m _ (by rw [first_prod]; exact hw)
  rw [vf,ite_eq_left e]

theorem enlarge {B : Set W} (hc : analytic B) {Z : Set (W × X)}
    (hz : LightfaceDelta11 Z) (hi : FieldInvariant TypicalConstantSelection.F Z)
    {P : X → X → Prop} (hg : good P)
    (hs : ∀ w ∈ B, ∃ x, Prod.mk w ⁻¹' Z = {y | P x y}) :
    ∃ V : Set (W × X), LightfaceDelta11 V ∧ FieldInvariant TypicalConstantSelection.F V ∧
      large V ∧ ∀ w ∈ B, Prod.mk w ⁻¹' V = Prod.mk w ⁻¹' Z := by
  have t : backup true = Set.univ := by ext; simp [backup]
  have f : backup false = {probe 0} := by ext; simp [backup]
  rcases hg with ⟨μ,hμ,hp⟩|hp|hp
  · have := hμ.1
    refine repair hc hz hi (fun S => 0 < μ S) (null_analytic hz hμ) ?_ true
      (by rw [t,measure_univ]; exact zero_lt_one) (fun _ h => .inl ⟨μ,hμ,h⟩)
    intro w hw
    obtain ⟨x,e⟩ := hs _ hw
    rw [e]; exact hp x
  · have g : analytic {w | ¬¬IsMeagre (Prod.mk w ⁻¹' Z)} := by
      simpa only [not_not] using meagre_analytic hz
    refine repair hc hz hi (fun S => ¬IsMeagre S) g ?_ true
      (by rw [t]; exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty)
      (fun _ h => .inr (.inl h))
    intro w hw
    obtain ⟨x,e⟩ := hs _ hw
    rw [e]; exact hp x
  refine repair hc hz hi (fun S => S.Nonempty ∧ IsSigmaCompact S) (compact_analytic hz)
    ?_ false (by rw [f]; exact ⟨Set.singleton_nonempty _,isCompact_singleton.isSigmaCompact⟩)
    (fun _ h => .inr (.inr h))
  intro w hw
  obtain ⟨x,e⟩ := hs _ hw
  rw [e]; exact hp x

end
end RealTests
end IU922

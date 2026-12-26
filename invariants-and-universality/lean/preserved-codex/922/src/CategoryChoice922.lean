import CompactChoice922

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

open Filter Set Topology

def Quantifier (T : Set X → Prop) := ∀ P : X → X → Prop, delta P →
  Both (fun x => T {y | P x y})

theorem A.wrap {α : Type} [Primcodable α] {p : X → Prop} (h : Simple p) :
    A (fun x (a : α) => p (RealTests.wrap x a)) :=
  A.pull (p := fun x (_ : ℕ) => p x) h (f := RealTests.wrap) (i := fun _ _ => 0)
    (by unfold RealTests.wrap zip probe
        exact pair_fn ((tape_fn 0).sub snd) (.lift (Computable.encode.comp fst))) (.lift (const 0))

theorem residual_test {P : X → X → Prop} (h : an P) :
    Simple (fun x => {y | P x y} ∈ residual X) := by
  classical
  obtain ⟨U,c,e⟩ := section_tree h
  let T := fun x s t => U x (s,t)
  have eq (x) : {y | P x y} = supports (T x) := Set.ext (e x)
  have a := ar_cert (V := fun r => T (data r)) (c _ (tape_fn 0))
  refine ⟨_,a,fun x _ => ?_⟩
  simp only [eq]
  constructor
  · intro hx
    obtain ⟨L,hL⟩ := residual_scheme hx
    let d := fun i => if L (decodeD (α := S × S) i).1 (decodeD (α := S × S) i).2 then 1 else 0
    have v : listed d = L := by
      funext s u
      simp only [listed,d,decodeD_encode]
      simp
    obtain ⟨r,hr⟩ := tape_surj (fun j => if j = 0 then x else d)
    exact ⟨r,hr 0,by rw [data,hr 0,hr 1]; simpa only [one_ne_zero,ite_false,ite_true,v]⟩
  rintro ⟨_,rfl,b⟩
  exact scheme_residual b

theorem nonmeagre_cylinder {U : Set X} (h : MeasurableSet U) :
    ¬IsMeagre U ↔ ∃ s : S, {y : X | y ∉ IU923.cyl s ∨ y ∈ U} ∈ residual X := by
  constructor
  · intro e
    obtain ⟨V,ho,he⟩ := h.residualEq_isOpen
    have g : ∀ᶠ y in residual X, y ∈ U ↔ y ∈ V := eventuallyEqSet_iff.mp he
    have l : V.Nonempty := by
      by_contra z
      exact e (g.mono fun y hy p => z ⟨y,hy.mp p⟩)
    obtain ⟨x,hx⟩ := l
    obtain ⟨s,_,_,hs⟩ := patch ho hx (u := []) (IU923.Category.mem_cyl_iff.mpr rfl) 0
    exact ⟨s,g.mono fun _ a => or_iff_not_imp_left.mpr fun k => a.mpr (hs (not_not.mp k))⟩
  rintro ⟨s,g⟩ e
  apply not_isMeagre_of_isOpen (cyl_clopen s).2 (occupied s)
  have f : ∀ᶠ y in residual X, y ∉ IU923.cyl s ∨ y ∈ U := g
  exact (f.and e).mono fun _ a => a.1.resolve_right a.2

theorem open_part {P : X → X → Prop} (h : an P) :
    an (fun x y => y ∉ IU923.cyl (decodeD (right (x 0))) ∨ P (left ∘ x) y) := by
  have f : Simple (fun z => P (left ∘ left ∘ z) (right ∘ z)) := by
    have k := an_simple (read_pair h)
    let u := fun (z : X) (_ : ℕ) => zip (left ∘ left ∘ z) (right ∘ z)
    have a : Fn (fun r (p : ℕ × ℕ) => u (data r) p.1 p.2) :=
      pair_fn ((((tape_fn 0).map pl.to_comp).map pl.to_comp).sub snd)
        (((tape_fn 0).map pr.to_comp).sub snd)
    exact (A.pull k (f := u) (i := fun _ i => i) a (.lift Computable.id)).iff fun _ _ =>
      by simp only [u,zip,left,right,Function.comp_def,unpair_pair]
  apply A.iso
  apply A.or _ f
  apply A.ar
  have s : Fn (fun r (_ : ℕ) => decodeD (α := S) (right (left (data r 0)))) :=
    ((((tape_fn 0).sub (const 0)).map pl.to_comp).map pr.to_comp).map pr_decodeD.to_comp
  simp only [cyl_eq,Set.mem_ofPred_eq,Function.comp_apply,pref_word]
  exact ((((IU923.word_fn ((tape_fn 0).map pr.to_comp)).comp
    (s.map list_length))).eq s).neg

theorem category_quantifier : Quantifier (fun U => ¬IsMeagre U) := by
  intro P hp
  constructor
  · have t : Simple (fun x => {y | y ∉ IU923.cyl (decodeD (right (x 0))) ∨ P (left ∘ x) y}
        ∈ residual X) := residual_test (open_part hp.1)
    apply (A.ex (s := fun x (_ : ℕ) (s : S) =>
        {y | y ∉ IU923.cyl (decodeD (right (wrap x s 0))) ∨ P (left ∘ wrap x s) y} ∈ residual X)
      ((A.wrap t).sub snd)).iff
    intro x _
    have m : MeasurableSet {y | P x y} :=
      (measurable_field hp).preimage (measurable_const.prodMk measurable_id)
    simpa only [wrap,zip,probe,left,right,Function.comp_def,unpair_pair,decodeD_encode,
      Set.mem_ofPred_eq] using (nonmeagre_cylinder m).symm
  exact A.iff (residual_test hp.2) (fun _ _ => not_not.symm)

end
end RealTests
end IU922

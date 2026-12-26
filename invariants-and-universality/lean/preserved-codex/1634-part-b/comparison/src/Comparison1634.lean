import M3Branch1634
import Borel1634
import Abstract1634
import PowerRestriction1634

/-! Arithmetic and the two Cohen alternatives of §16.3.4(b).
In this file the ground is the intermediate universe. The forcing
before that ground belongs to the locked-row construction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonBV EastonGround IU1631 IU1632
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

structure Arithmetic (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  preserved : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : B) = ⊥
  continuum : Power B ℵ₀ K2
  subsets : Power B K1 K3

/-- The arithmetic at the two alternative endings, with both lower
and upper bounds quantified over actual W-names. -/
theorem cohenArithmetic (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (h1 : (2 : Cardinal.{u}) ^ K1 = K3) : Arithmetic (PosetRO (Add K2.{u})) := by
  have hω := (lowPowers hCH).2.1
  have h := add_higher inf2 hω inf1 (show K2 ≤ (2 : Cardinal.{u}) ^ K1 by
    rw [h1]; exact le_succ _)
  rw [h1] at h
  exact ⟨add_preserved K2,add_continuum (inf1.trans_lt (lt_succ _)) hω,h⟩

theorem groundSquare (h : (faces 1 κ).ground κ (1 : Cardinal.{u}).ord) :
    ∃ F : Color κ → Color κ → Color κ,
      ∀ a : Color κ → Color κ → Color κ,
        ∃ f g : Color κ → Color κ, ∀ i j, a i j = F (f i) (g j) := by
  let J := C (1 : Cardinal.{u})
  have hJ : #J = 1 := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp (hJ.trans (show #(PUnit.{u+1}) = 1 from mk_punit).symm)
  let j := e.symm PUnit.unit
  have hj (k : J) : k = j := e.injective (Subsingleton.elim _ _)
  obtain ⟨L,hL⟩ := h
  let t (x y : C κ) (i : Fin 2) := if i = 0 then x else y
  refine ⟨fun x y => L j PUnit.unit (fun i => t y x i.down), fun a => ?_⟩
  obtain ⟨k,f,hf⟩ := hL (fun v => a (v.2 0) (v.2 1))
  rw [hj k] at hf
  refine ⟨fun x => f ⟨⟨1⟩,fun _ => x⟩, fun y => f ⟨⟨0⟩,fun _ => y⟩, fun i l => ?_⟩
  refine (hf ⟨PUnit.unit,t i l⟩).trans (congrArg (L j PUnit.unit) ?_)
  funext k
  rcases k with ⟨k⟩
  cases k using Fin.cases with
  | zero =>
    apply congrArg f
    exact congrArg (fun v : Fin 1 → C κ => (⟨⟨0⟩,v⟩ : (faces 1 κ).Key))
      (funext fun q => by rw [Subsingleton.elim q 0]; rfl)
  | succ r =>
    rw [Subsingleton.elim r 0]
    apply congrArg f
    exact congrArg (fun v : Fin 1 → C κ => (⟨⟨1⟩,v⟩ : (faces 1 κ).Key))
      (funext fun q => by rw [Subsingleton.elim q 0]; rfl)

/-- The two positive square formulations use the same κ for the
positions and the colours. We also exclude binary Borel universal tests. -/
theorem afterGroundSquare (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (h1 : (2 : Cardinal.{u}) ^ K1 = K3)
    (hg : (faces 1 K2.{u}).ground K2 (1 : Cardinal.{u}).ord) :
    Arithmetic (PosetRO (Add K2.{u})) ∧
    One (PosetRO (Add K2.{u})) K2 1 ∧
    Borel.abstractTruth K2 (PosetRO (Add K2.{u})) = ⊤ ∧
    Borel.borelTruth K2 (PosetRO (Add K2.{u})) = ⊥ ∧
    Borel.binaryBorelTruth K2 (PosetRO (Add K2.{u})) = ⊥ := by
  have hω := (lowPowers hCH).2.1
  exact ⟨cohenArithmetic hCH h1,
    ((add_transfer inf2 hω).systems _).ascend _ hg,
    Borel.add_abstract inf2 hω (groundSquare hg),
    Borel.noBorel K2 (lt_succ _), Borel.noBinaryBorel K2 (lt_succ _)⟩

/-- The restriction implication on a complete composite forcing, with
no size assumption on the set of names in the ambient universe. -/
theorem lowRestriction [Nontrivial B] (h : Power B ℵ₀ K2) :
    Borel.abstractTruth K2 B ≤ Borel.ordinaryRestriction K2 K1 B ∧
    Borel.ordinaryRestriction K2 K1 B = Borel.binaryRestriction K2 K1 B := by
  have e := Borel.restriction_eq B inf2 (le_succ K1)
  exact ⟨(Borel.power_restriction inf2 (le_succ K1) h).trans_eq e.symm,e⟩

end IU1634
#print axioms IU1634.cohenArithmetic
#print axioms IU1634.afterGroundSquare
#print axioms IU1634.lowRestriction

import IUPrinted15122ActualStoneClopenRepresentationAndSeparation
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Topology TopologicalSpace
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector
open StonePoint

universe u v
noncomputable section

variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C]

/-- Pullback of the actual Stone ultrafilter along a bounded
Boolean homomorphism. -/
def pullbackStonePoint (f : BoundedLatticeHom B C) (p : StonePoint C) : StonePoint B where
  mem b := p.mem (f b)
  top_mem := by simpa only [map_top] using p.top_mem
  bot_notMem := by simpa only [map_bot] using p.bot_notMem
  inf_mem b c := by simpa only [map_inf] using p.inf_mem (f b) (f c)
  sup_mem b c := by simpa only [map_sup] using p.sup_mem (f b) (f c)
  compl_mem b := by simpa only [map_compl'] using p.compl_mem (f b)

theorem continuous_pullbackStonePoint (f : BoundedLatticeHom B C) :
    Continuous (pullbackStonePoint f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨b,rfl⟩
  exact basic_open (f b)

private theorem point_ext {p q : StonePoint B} (he : ∀ b, p.mem b ↔ q.mem b) : p = q := by
  have hm : p.mem = q.mem := funext (fun b => propext (he b))
  cases p
  cases q
  cases hm
  rfl

/-- The ideal generated downward by the image of the ideal dual
to the given Stone point. It is proper when the Boolean map is
an embedding. -/
private def imageFalseIdeal (f : BoundedLatticeHom B C) (p : StonePoint B) : Order.Ideal C :=
  Order.IsIdeal.toIdeal (I := {c | ∃ b : B, ¬ p.mem b ∧ c ≤ f b}) ⟨
    (by
      intro a b hab hb
      obtain ⟨z,hz,hb⟩ := hb
      exact ⟨z,hz,hab.trans hb⟩),
    ⟨⊥,⊥,p.bot_notMem,bot_le⟩,
    (by
      rintro a ⟨x,hx,hax⟩ b ⟨y,hy,hby⟩
      refine ⟨f (x ⊔ y),⟨x ⊔ y,?_,le_rfl⟩,?_ ,?_⟩
      · exact fun h => ((p.sup_mem x y).mp h).elim hx hy
      · exact hax.trans (by rw [map_sup]; exact le_sup_left)
      · exact hby.trans (by rw [map_sup]; exact le_sup_right))⟩

theorem pullbackStonePoint_surjective (f : BoundedLatticeHom B C)
    (hf : Function.Injective f) : Function.Surjective (pullbackStonePoint f) := by
  classical
  intro p
  let I := imageFalseIdeal f p
  have hI : I.IsProper := by
    apply Order.Ideal.isProper_iff_top_notMem.mpr
    rintro ⟨b,hb,ht⟩
    have he : b = ⊤ := hf ((top_le_iff.mp ht).trans (map_top f).symm)
    exact hb (he.symm ▸ p.top_mem)
  obtain ⟨J,hIJ,hJ⟩ := hI.exists_le_maximal
  let _ : J.IsMaximal := hJ
  let q := pointFromPrimeIdeal J (inferInstance : J.IsPrime)
  have hNeg (b : B) (hb : ¬ p.mem b) : ¬ q.mem (f b) := by
    intro hq
    exact ((pointFromPrimeIdeal_mem J _ (f b)).mp hq) (hIJ ⟨b,hb,le_rfl⟩)
  refine ⟨q,point_ext fun b => ?_⟩
  change q.mem (f b) ↔ p.mem b
  constructor
  · intro h
    exact Classical.byContradiction (fun hb => hNeg b hb h)
  · intro hp
    by_contra h
    have hn : ¬ p.mem bᶜ := fun hc => (p.compl_mem b).mp hc hp
    have hqc : q.mem (f bᶜ) := by
      rw [map_compl' f]
      exact (q.compl_mem (f b)).mpr h
    exact hNeg bᶜ hn hqc

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- The original ordinary Boolean-power arrow of L2321, built by
pullback along the actual surjective Stone map. -/
def booleanPowerHomOfBooleanHom (f : BoundedLatticeHom B C) :
    Hom σ (BooleanPower B A) (BooleanPower C A) where
  toFun a := a.comap ⟨pullbackStonePoint f,continuous_pullbackStonePoint f⟩
  preserves _ _ := LocallyConstant.ext fun _ => rfl

theorem booleanPowerHomOfBooleanEmbedding_injective (f : BoundedLatticeHom B C)
    (hf : Function.Injective f) : Function.Injective (booleanPowerHomOfBooleanHom (σ := σ) (A := A) f).toFun := by
  intro x y h
  apply LocallyConstant.ext
  intro p
  obtain ⟨q,rfl⟩ := pullbackStonePoint_surjective f hf p
  exact congrArg (fun a : BooleanPower C A => a q) h

/-- Code an actual power element by all its genuine clopen fibers.
Cardinality therefore depends on the Boolean base, not on the size
of its Stone space. -/
def clopenFiberCode (f : BooleanPower C A) : A → C := fun a =>
  canonicalClopenOrderIso.symm ⟨{p | f p = a},f.isLocallyConstant.isClopen_fiber a⟩

theorem clopenFiberCode_injective : Function.Injective (clopenFiberCode (C := C) (A := A)) := by
  intro f g h
  apply LocallyConstant.ext
  intro p
  let a := f p
  have he := (canonicalClopenOrderIso (B := C)).symm.injective (congrFun h a)
  have hm : p ∈ (⟨{p | g p = a},g.isLocallyConstant.isClopen_fiber a⟩ : Clopens (StonePoint C)) :=
    he ▸ (show p ∈ (⟨{p | f p = a},f.isLocallyConstant.isClopen_fiber a⟩ :
      Clopens (StonePoint C)) from rfl)
  exact (show g p = a from hm).symm

theorem booleanPower_card_le_infinite [Finite A]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hC : #(C : Type u) ≤ κ) :
    #(BooleanPower C A) ≤ κ := by
  let _ : Fintype A := Fintype.ofFinite A
  have ha : #(A : Type u) = (Nat.card A : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype,Nat.card_eq_fintype_card]
  calc
    _ ≤ #(A → C) := Cardinal.mk_le_of_injective clopenFiberCode_injective
    _ = #C ^ (Nat.card A : Cardinal.{u}) := by simp only [Cardinal.mk_arrow,Cardinal.lift_id,ha]
    _ ≤ κ ^ (Nat.card A : Cardinal.{u}) := Cardinal.power_le_power_right hC
    _ ≤ κ := Cardinal.power_nat_le hκ

theorem finite_boolean_power_card_le_infinite (r : ℕ) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 ≤ κ) (hC : #(C : Type u) ≤ κ) : #(Fin r → C) ≤ κ := by
  calc
    _ = #C ^ (r : Cardinal.{u}) := by
      rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.lift_mk_fin]
    _ ≤ κ ^ (r : Cardinal.{u}) := Cardinal.power_le_power_right hC
    _ ≤ κ := Cardinal.power_nat_le hκ

/-- The legitimate finite-power inference: the induced ordinary map
lands in A[C^r], not in the smaller fixed target A[C], and its actual
carrier fits the same infinite host-size bound. -/
theorem booleanPower_lift_into_enlarged_finite_host [Finite A]
    (r : ℕ) (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hC : #(C : Type u) ≤ κ)
    (f : BoundedLatticeHom B (Fin r → C)) (hf : Function.Injective f) :
    (∃ j : Hom σ (BooleanPower B A) (BooleanPower (Fin r → C) A), Function.Injective j.toFun) ∧
      #(BooleanPower (Fin r → C) A) ≤ κ :=
  ⟨⟨booleanPowerHomOfBooleanHom f,booleanPowerHomOfBooleanEmbedding_injective f hf⟩,
    booleanPower_card_le_infinite κ hκ (finite_boolean_power_card_le_infinite r κ hκ hC)⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.booleanPowerHomOfBooleanEmbedding_injective
#print axioms InvariantsUniversality.ResidualDetector.booleanPower_lift_into_enlarged_finite_host

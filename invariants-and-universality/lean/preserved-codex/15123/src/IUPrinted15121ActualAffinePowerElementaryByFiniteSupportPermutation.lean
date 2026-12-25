import IUPrinted15121ActualAbelianOrdinaryHostNumberOne
import IUPrinted15121ActualFiniteCoefficientWitnessMoveFixesOriginalParameters
import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead

open Set Module FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A H : Type u} [AlgebraOf σ A] [AlgebraOf σ H]

def actualOrdinaryEmbedding (f : Hom σ A H) (hf : Function.Injective f.toFun) :
    σ.actualFirstOrderLanguage.Embedding A H where
  toFun := f.toFun
  inj' := hf
  map_fun' o x := f.preserves o.1 (fun i => x (Fin.cast o.2 i))
  map_rel' r _ := Empty.elim r

def actualOrdinaryEquiv (f : Hom σ A H) (hf : Function.Bijective f.toFun) :
    σ.actualFirstOrderLanguage.Equiv A H where
  toEquiv := Equiv.ofBijective f.toFun hf
  map_fun' o x := f.preserves o.1 (fun i => x (Fin.cast o.2 i))
  map_rel' r _ := Empty.elim r

namespace ActualAffineCoefficient

open scoped BigOperators

variable [Finite A] [AddCommGroup A]
variable {e : ℕ} [Module (ZMod e) A] [NeZero e]
variable {B D I J : Type u} [BooleanAlgebra B] [BooleanAlgebra D]

set_option maxRecDepth 4000 in
/-- An affine coordinate inclusion with an infinite source roster
is elementary in the *original* finitary signature. At Tarski–Vaught
the only operation on a witness is a genuine permutation of its
finite coefficient support, fixing the original parameters and 1. -/
def actual_affine_boolean_power_elementary_embedding [Infinite I]
    (b : Basis I (ZMod e) (LocallyConstant (StonePoint B) (ZMod e)))
    (d : Basis J (ZMod e) (LocallyConstant (StonePoint D) (ZMod e)))
    (ι : I ↪ J) (i₀ : I) (j₀ : J) (h₀ : b i₀ = 1) (h₁ : d j₀ = 1) (hi : ι i₀ = j₀)
    (c : σ.Op → A) (f : ∀ p : σ.Op, Fin (σ.arity p) → A →ₗ[ZMod e] A)
    (h : ∀ (p : σ.Op) (x : Fin (σ.arity p) → A),
      AlgebraOf.eval p x = c p + ∑ i, f p i (x i)) :
    σ.actualFirstOrderLanguage.ElementaryEmbedding (BooleanPower B A) (BooleanPower D A) := by
  classical
  let R := ZMod e
  let g := affineBooleanPowerEmbedding b d ι i₀ j₀ h₀ h₁ hi c f h
  let incl := actualOrdinaryEmbedding g (pointedPowerModuleMap_injective b d ι)
  have hIncl (x : BooleanPower B A) :
      coordinates d (incl x) = actualCoefficientRosterInclusion (R := R) ι (coordinates b x) :=
    (coordinates d).apply_symm_apply _
  apply incl.toElementaryEmbedding
  intro n φ x a hφ
  obtain ⟨p,w,hp,hPars,hW⟩ := actual_coefficient_witness_move (R := R) ι
    (fun i => coordinates b (x i)) (coordinates d a) j₀ ⟨i₀,hi⟩
  let y : BooleanPower B A := (coordinates b).symm w
  let perm := affineBooleanPowerEmbedding d d p.toEmbedding j₀ j₀ h₁ h₁ hp c f h
  have hPerm (a : BooleanPower D A) :
      coordinates d (perm.toFun a) = (coordinates d a).mapDomain p :=
    (coordinates d).apply_symm_apply _
  have hSurj : Function.Surjective perm.toFun := by
    intro z
    refine ⟨(coordinates d).symm ((coordinates d z).mapDomain p.symm),?_⟩
    apply (coordinates d).injective
    rw [hPerm,(coordinates d).apply_symm_apply,← Finsupp.mapDomain_comp]
    have hi : (p : J → J) ∘ p.symm = id := funext p.apply_symm_apply
    rw [hi]
    exact Finsupp.mapDomain_id
  let P := (actualOrdinaryEquiv perm ⟨pointedPowerModuleMap_injective d d p.toEmbedding,hSurj⟩).toElementaryEmbedding
  have hfix : (P : BooleanPower D A → BooleanPower D A) ∘ (incl ∘ x) = incl ∘ x := by
    funext i
    apply (coordinates d).injective
    change coordinates d (perm.toFun (incl (x i))) = coordinates d (incl (x i))
    rw [hPerm,hIncl]
    exact hPars i
  have hmove : P a = incl y := by
    apply (coordinates d).injective
    change coordinates d (perm.toFun a) = coordinates d (incl y)
    rw [hPerm,hIncl,(coordinates b).apply_symm_apply]
    exact hW
  have hread := (P.map_boundedFormula φ default (Fin.snoc (incl ∘ x) a)).2 hφ
  have hEmpty : (P : BooleanPower D A → BooleanPower D A) ∘ (default : Empty → BooleanPower D A) =
      default := funext (fun i => Empty.elim i)
  rw [hEmpty,Fin.comp_snoc,hfix,hmove] at hread
  exact ⟨y,hread⟩

end ActualAffineCoefficient
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actual_affine_boolean_power_elementary_embedding

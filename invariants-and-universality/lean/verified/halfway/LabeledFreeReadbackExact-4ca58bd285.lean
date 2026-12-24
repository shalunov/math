module
public import ModularTruncationCoherenceExact
public import CoordinateLiteralPrimeBasisExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators Coordinates LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem assemble_mapDomain_relabel {X Y A : Type*} [AddCommGroup A] (f : X → Y)
    (a : Y → A) (p : X →₀ ℤ) :
    assemble a (Finsupp.mapDomain f p) = assemble (a ∘ f) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [Finsupp.mapDomain_add,map_add,map_add,hp,hq]
  | single x n => rw [Finsupp.mapDomain_single,assemble_single,assemble_single,Function.comp_apply]

theorem integerResidues_mapDomain {X Y : Type*} (f : X → Y) (m : ℕ) (p : X →₀ ℤ) :
    integerResidues Y m (Finsupp.mapDomain f p) = Finsupp.mapDomain f (integerResidues X m p) := by
  exact DFunLike.congr_fun (Finsupp.mapDomain.addMonoidHom_comp_mapRange f (Int.castAddHom (ZMod m))) p |>.symm

theorem labeled_free_clipped_joint_rep {A X : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    (b : PrimeLiftFamily A X) (read : X → A) (hread : ∀ p i, read (b.label p i) = b.lift p i)
    (m : ℕ) (hm : 0 < m) (x : A) :
    quotientMod A m (assemble read (freeTruncation m hm (homToR hA b x))) = quotientMod A m x := by
  let z := freeTruncation m hm (homToR hA b x)
  apply (primeCRT A m hm).injective
  funext p
  simp only [primeCRT_apply,moduloReduction_quotient]
  let k := m.factorization p.val
  let P := modPrimeIndex m p
  let n := p.val ^ k
  have hn : 0 < n := Nat.pow_pos (Nat.pos_of_mem_primeFactors p.property)
  let E := liftedBasisPower hA (b.basis P) (b.lift P) (b.lifted P) k
  obtain ⟨c,hc⟩ := integerResidues_surjective (b.index P) n hn (E (quotientMod A n x))
  let z₀ := Finsupp.mapDomain (b.label P) c
  have hz₀ : integerResidues X n z₀ = powerRead hA b P k x := by
    rw [integerResidues_mapDomain,hc]
    rfl
  have hz : integerResidues X n z = integerResidues X n z₀ := by
    rw [← integerResidues_reduce (primeFactorPow_dvd m hm p),hz₀]
    change reduceResidues X _ (integerResidues X m (freeTruncation m hm (homToR hA b x))) = _
    rw [freeTruncation_residue,homToR_modulo,gluedRead_spec]
  obtain ⟨d,hd⟩ : ∃ d : X →₀ ℤ, n • d = z-z₀ := by
    have h : integerResidues X n (z-z₀) = 0 := by rw [map_sub,hz,sub_self]
    have e' : z-z₀ ∈ (integerResidues X n).ker := AddMonoidHom.mem_ker.mpr h
    rw [integerResidues_ker] at e'
    exact e'
  have eq : quotientMod A n (assemble read z) = quotientMod A n (assemble read z₀) :=
    quotientMod_eq_iff.mpr ⟨assemble read d,by rw [← map_nsmul,hd,map_sub]⟩
  refine eq.trans ?_
  change quotientMod A n (assemble read (Finsupp.mapDomain (b.label P) c)) = _
  rw [assemble_mapDomain_relabel]
  have er : read ∘ b.label P = b.lift P := funext (hread P)
  rw [er]
  apply E.injective
  rw [liftedBasisPower_assemble]
  exact hc

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.labeled_free_clipped_joint_rep

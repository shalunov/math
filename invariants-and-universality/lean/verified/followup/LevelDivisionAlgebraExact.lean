module
public import LevelDivisionMultiResiduesExact

@[expose] public section
universe u

namespace InvariantsUniversality.LevelDivision
open IU.Root.Ch17.JointGroups
open scoped BigOperators
noncomputable section

abbrev CompletionForm (X : Type u) (r : ℕ) :=
  MultilinearMap ℤ (fun _ : Fin r => FactorialCompletion X) (TorsionValues X)

def readResidueForm {X : Type u} {r m : ℕ} (hm : 0 < m)
    (g : ResidueMultilinear X r m (TorsionValues X)) : CompletionForm X r :=
  g.compLinearMap (fun _ => (reduce X m hm).toIntLinearMap)

def IsAtLevel {X : Type u} {r : ℕ} (f : CompletionForm X r) {m : ℕ} (hm : 0 < m) : Prop :=
  (∃ g : ResidueMultilinear X r m (TorsionValues X), f = readResidueForm hm g) ∧ ∀ x, m • f x = 0

theorem promote_level {X : Type u} {r m n : ℕ} {f : CompletionForm X r}
    (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) (hf : IsAtLevel f hm) : IsAtLevel f hn := by
  obtain ⟨⟨g, rfl⟩, htor⟩ := hf
  refine ⟨⟨g.compLinearMap (fun _ => (reduceResidues X h).toIntLinearMap), ?_⟩,
    fun x => nsmul_zero_of_dvd_here (htor x) h⟩
  apply MultilinearMap.ext
  intro x
  change g (fun i => reduce X m hm (x i)) =
    g (fun i => reduceResidues X h (reduce X n hn (x i)))
  exact congrArg g (funext (fun i => (reduce_mod_of_dvd hm hn h (x i)).symm))

def LevelForms (X : Type u) (r : ℕ) : AddSubgroup (CompletionForm X r) where
  carrier := {f | ∃ (m : ℕ) (hm : 0 < m), IsAtLevel f hm}
  zero_mem' := ⟨1, Nat.one_pos, ⟨⟨0, rfl⟩, fun _ => nsmul_zero _⟩⟩
  add_mem' := by
    rintro f g ⟨m, hm, hfm⟩ ⟨n, hn, hgn⟩
    let hpos := Nat.mul_pos hm hn
    obtain ⟨⟨a, rfl⟩, ha⟩ := promote_level hm hpos (dvd_mul_right m n) hfm
    obtain ⟨⟨b, rfl⟩, hb⟩ := promote_level hn hpos (dvd_mul_left n m) hgn
    refine ⟨m * n, hpos, ⟨⟨a + b, rfl⟩, fun x => ?_⟩⟩
    rw [add_apply, nsmul_add, ha x, hb x, add_zero]
  neg_mem' := by
    rintro f ⟨n, hn, ⟨g, rfl⟩, h⟩
    refine ⟨n, hn, ⟨⟨-g, rfl⟩, fun x => ?_⟩⟩
    rw [neg_apply, smul_neg, h x, neg_zero]

def basisTuple {X : Type u} {r : ℕ} (p : Fin r → X) : Fin r → FactorialCompletion X :=
  fun i => completionBasis (p i)

theorem exists_rootStage {X : Type u} {m d r : ℕ} (hd : 0 < d)
    (f : CompletionForm X r) (hf : ∀ x, m • f x = 0) :
    ∃ g : ResidueMultilinear X r (m * d) (killedBy (TorsionValues X) (m * d)),
      ∀ p, (g (fun i => stageUnit (m * d) (p i))).val = coordinateRoot d (f (basisTuple p)) := by
  let v (p : Fin r → X) : killedBy (TorsionValues X) (m * d) :=
    ⟨coordinateRoot d (f (basisTuple p)), mem_killedBy.mpr (coordinateRoot_level hd (hf _))⟩
  obtain ⟨g, hg⟩ := basis_values_extend_on_residues v (fun p => by
    apply Subtype.ext
    exact mem_killedBy.mp (v p).property)
  exact ⟨g, fun p => congrArg Subtype.val (hg p)⟩

def rootStage {X : Type u} {m d r : ℕ} (hd : 0 < d)
    (f : CompletionForm X r) (hf : ∀ x, m • f x = 0) :
    ResidueMultilinear X r (m * d) (TorsionValues X) :=
  (killedBy _ (m * d)).subtype.toIntLinearMap.compMultilinearMap (exists_rootStage hd f hf).choose

theorem rootStage_basis {X : Type u} {m d r : ℕ} (hd : 0 < d)
    (f : CompletionForm X r) (hf : ∀ x, m • f x = 0) (p : Fin r → X) :
    rootStage hd f hf (fun i => stageUnit (m * d) (p i)) = coordinateRoot d (f (basisTuple p)) :=
  (exists_rootStage hd f hf).choose_spec p

def levelRoot {X : Type u} {m d r : ℕ} (hm : 0 < m) (hd : 0 < d)
    (f : CompletionForm X r) (hf : IsAtLevel f hm) : CompletionForm X r :=
  readResidueForm (Nat.mul_pos hm hd) (rootStage hd f hf.2)

theorem levelRoot_at_level {X : Type u} {m d r : ℕ} (hm : 0 < m) (hd : 0 < d)
    (f : CompletionForm X r) (hf : IsAtLevel f hm) :
    IsAtLevel (levelRoot hm hd f hf) (Nat.mul_pos hm hd) := by
  refine ⟨⟨_, rfl⟩, fun x => ?_⟩
  change (m * d) • ((exists_rootStage hd f hf.2).choose _).val = 0
  exact mem_killedBy.mp (((exists_rootStage hd f hf.2).choose _).property)

theorem levelRoot_scalar_eq {X : Type u} {m d r : ℕ} (hm : 0 < m) (hd : 0 < d)
    (f : CompletionForm X r) (hf : IsAtLevel f hm) :
    d • levelRoot hm hd f hf = f := by
  obtain ⟨a, ha⟩ := hf.1
  let na := (reduceResidues X (dvd_mul_right m d)).toIntLinearMap
  have h : d • rootStage hd f hf.2 = a.compLinearMap (fun _ => na) := by
    apply residueMultilinear_ext_on_basis (Nat.mul_pos hm hd)
    intro p
    rw [smul_apply, rootStage_basis, coordinateRoot_spec hd]
    have e := congrArg (fun G : CompletionForm X r => G (basisTuple p)) ha
    change f (basisTuple p) = a (fun i => reduce X m hm (completionBasis (p i))) at e
    simp only [reduce_completionBasis] at e
    change f (basisTuple p) = a (fun i =>
      reduceResidues X (dvd_mul_right m d) (stageUnit (m * d) (p i)))
    simp only [reduceResidues_stageUnit]
    exact e
  apply MultilinearMap.ext
  intro x
  have e := congrArg (fun a : ResidueMultilinear X r (m*d) (TorsionValues X) =>
    a (fun i => reduce X (m*d) (Nat.mul_pos hm hd) (x i))) h
  change d • levelRoot hm hd f hf x =
    a (fun i => reduceResidues X (dvd_mul_right m d)
      (reduce X (m * d) (Nat.mul_pos hm hd) (x i))) at e
  have heq : (fun i => reduceResidues X (dvd_mul_right m d)
      (reduce X (m * d) (Nat.mul_pos hm hd) (x i))) =
      (fun i => reduce X m hm (x i)) :=
    funext (fun i => reduce_mod_of_dvd hm (Nat.mul_pos hm hd) (dvd_mul_right m d) (x i))
  rw [heq] at e
  exact e.trans (congrArg (fun G : CompletionForm X r => G x) ha).symm

theorem actual_level_forms_divisible_nat {X : Type u} {r : ℕ} (d : ℕ) (hd : 0 < d)
    (f : LevelForms X r) : ∃ g : LevelForms X r, d • g = f := by
  obtain ⟨m, hm, hf⟩ := f.property
  exact ⟨⟨levelRoot hm hd f.val hf, ⟨m*d, Nat.mul_pos hm hd, levelRoot_at_level hm hd f.val hf⟩⟩,
    Subtype.ext (levelRoot_scalar_eq hm hd f.val hf)⟩

theorem levelRoot_finite_eval {X : Type u} {m d r : ℕ} (hm : 0 < m) (hd : 0 < d)
    (f : CompletionForm X r) (hf : IsAtLevel f hm) (x : Fin r → FactorialCompletion X) :
    let v (i : Fin r) := reduce X (m * d) (Nat.mul_pos hm hd) (x i)
    levelRoot hm hd f hf x =
      ∑ p ∈ Fintype.piFinset (fun i => (v i).support),
        (∏ i, ((v i (p i)).val : ℤ)) • coordinateRoot d (f (basisTuple p)) := by
  classical
  dsimp only [levelRoot, readResidueForm, MultilinearMap.compLinearMap_apply,
    AddMonoidHom.coe_toIntLinearMap]
  rw [residueMultilinear_sum_formula (Nat.mul_pos hm hd)]
  simp_rw [rootStage_basis]

end
end InvariantsUniversality.LevelDivision

#print axioms InvariantsUniversality.LevelDivision.actual_level_forms_divisible_nat
#print axioms InvariantsUniversality.LevelDivision.levelRoot_finite_eval

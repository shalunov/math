module
public import SuccessiveRootsMixedAtomExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
noncomputable section

variable {S : Type u} [AddCommGroup S] {D : Type v} [AddCommGroup D] {j : ℕ}

def rightLabel : Atom S → Labels S := Sum.elim (fun _ => (fun _ => 0, fun _ => false)) id

def freeRaw (f : (Fin j → Labels S) → D) (a : Fin j → Atom S) : D :=
  if (∃ i, torsionWitness (a i)) then 0 else f (fun i => rightLabel (a i))

theorem freeRaw_zero (f : (Fin j → Labels S) → D) (a : Fin j → Atom S)
    (h : ∃ i, torsionWitness (a i)) : freeRaw f a = 0 := by simp [freeRaw,h]

theorem freeRaw_lawful (f : (Fin j → Labels S) → D) : Lawful (freeRaw f) := by
  classical
  intro a i t w
  have z (x : S) : freeRaw f (Function.update a i (.inl x)) = 0 :=
    freeRaw_zero _ _ ⟨i,x,Function.update_self _ _ _⟩
  rw [z,z,z,zero_add]

def freeOnly (f : (Fin j → Labels S) → D) : Table (Stage S) j D :=
  extendAtoms (freeRaw f) (freeRaw_lawful f)

theorem freeOnly_at (f : (Fin j → Labels S) → D) (a : Fin j → Atom S) :
    freeOnly f (fun i => atomValue (a i)) = freeRaw f a := extendAtoms_at _ _ _

theorem freeOnly_free (f : (Fin j → Labels S) → D) (a : Fin j → Labels S) :
    freeOnly f (fun i => freeOne S (a i)) = f a := by
  change freeOnly f (fun i => atomValue (.inr (a i))) = _
  rw [freeOnly_at]
  have hh : ¬ ∃ i, torsionWitness ((fun i => (Sum.inr (a i) : Atom S)) i) := by
    rintro ⟨i,t,h⟩
    exact Sum.inr_ne_inl h
  simp [freeRaw,hh,rightLabel]

def projFree : Stage S →ₗ[ℤ] Stage S :=
  ((freeIn S).comp (AddMonoidHom.snd S (Free S))).toIntLinearMap

theorem freeOnly_proj (f : (Fin j → Labels S) → D) :
    freeOnly f = (freeOnly f).compLinearMap (fun _ => projFree) := by
  apply stages_ext_atoms
  intro a
  by_cases hh : ∃ i, torsionWitness (a i)
  · obtain ⟨i,t,ht⟩ := hh
    rw [freeOnly_at,freeRaw_zero _ _ ⟨i,t,ht⟩,MultilinearMap.compLinearMap_apply]
    symm
    apply (freeOnly f).map_coord_zero i
    change projFree (atomValue (a i)) = 0
    rw [ht]
    rfl
  · rw [MultilinearMap.compLinearMap_apply]
    congr 1
    funext i
    cases e : a i with
    | inl t => exact (hh ⟨i,t,e⟩).elim
    | inr y => rfl

theorem freeOnly_with (f : (Fin j → Labels S) → D) (x : Fin j → Stage S)
    (i : Fin j) (t : S) (ht : x i = baseIn S t) : freeOnly f x = 0 := by
  conv_lhs => rw [freeOnly_proj f]
  apply (freeOnly f).map_coord_zero i
  change projFree (x i) = 0
  rw [ht]
  rfl

theorem freeOnly_next (f : (Fin j → Labels S) → D) (n : ℕ) (y : Fin j → Labels S) :
    freeOnly f (fun i => nextStage S n (freeOne S (y i))) = (n+2)^j • f y := by
  conv_lhs => rw [freeOnly_proj f]
  change freeOnly f (fun i => projFree (nextStage S n (freeOne S (y i)))) = _
  have e (i : Fin j) : projFree (nextStage S n (freeOne S (y i))) =
      ((n+2:ℕ):ℤ) • freeOne S (y i) := by
    rw [nextStage_freeOne,map_add,map_nsmul]
    change (0 : Stage S) + (n+2) • freeOne S (y i) = _
    rw [zero_add,natCast_zsmul]
  simp_rw [e]
  rw [MultilinearMap.map_smul_univ,freeOnly_free,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_pow,natCast_zsmul]

variable (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0)

def mixedCorrection (b : Table S j D) (n : ℕ) (y : Fin j → Labels S) : D :=
  mixedOnly hS b (n+1) (fun i => nextStage S n (freeOne S (y i)))

def completedStage (b : Table S j D) (a : ℕ → (Fin j → Labels S) → D) (n : ℕ) :
    Table (Stage S) j D :=
  mixedOnly hS b n + freeOnly (a n)

theorem completedStage_step (b : Table S j D) (a : ℕ → (Fin j → Labels S) → D)
    (ha : ∀ n y, a n y = mixedCorrection hS b n y + (n+2)^j • a (n+1) y) (n : ℕ) :
    completedStage hS b a n =
      (completedStage hS b a (n+1)).compLinearMap (fun _ => (nextStage S n).toIntLinearMap) := by
  apply stages_ext_atoms
  intro x
  change mixedOnly hS b n (fun i => atomValue (x i)) + freeOnly (a n) (fun i => atomValue (x i)) =
    mixedOnly hS b (n+1) (fun i => nextStage S n (atomValue (x i))) +
    freeOnly (a (n+1)) (fun i => nextStage S n (atomValue (x i)))
  by_cases hh : ∃ i, torsionWitness (x i)
  · obtain ⟨i,t,ht⟩ := hh
    have h₁ : atomValue (x i) = baseIn S t := by rw [ht]; rfl
    have h₂ : nextStage S n (atomValue (x i)) = baseIn S t := by rw [h₁,nextStage_base]
    rw [freeOnly_with _ _ i t h₁, freeOnly_with _ _ i t h₂,add_zero,add_zero,
      mixedOnly_with hS b n _ (annihilator_pos hS t) _ i t h₁ (annihilator_kills hS t),
      mixedOnly_with hS b (n+1) _ (annihilator_pos hS t) _ i t h₂ (annihilator_kills hS t)]
    change readMixed b n _ (annihilator_pos hS t) _ =
      readMixed b (n+1) _ (annihilator_pos hS t) _
    simp_rw [← stageMap_next n]
    exact readMixed_change_stage b (Nat.le_succ n) (annihilator_pos hS t) _ i t h₁ (annihilator_kills hS t)
  · have e : x = fun i => .inr (rightLabel (x i)) := by
      funext i
      cases h : x i with
      | inl t => exact (hh ⟨i,t,h⟩).elim
      | inr y => rfl
    let y : Fin j → Labels S := fun i => rightLabel (x i)
    have ee : x = fun i => .inr (y i) := e
    conv_lhs => rw [mixedOnly_at,mixedRaw,dite_eq_right hh,zero_add]
    rw [ee]
    change freeOnly (a n) (fun i => freeOne S (y i)) =
      mixedCorrection hS b n y + freeOnly (a (n+1)) (fun i => nextStage S n (freeOne S (y i)))
    rw [freeOnly_free,freeOnly_next]
    exact ha n y

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.completedStage_step

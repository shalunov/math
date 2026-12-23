module
public import SuccessiveRootsStageAtomExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
noncomputable section

variable {S : Type u} [AddCommGroup S] {D : Type v} [AddCommGroup D] {j : ℕ}

def stageProject (n m : ℕ) (hm : 0 < m) : Stage S →ₗ[ℤ] S :=
  ((AddMonoidHom.fst S (Free S)).comp
       (stageMap S n (clearStage n m) (le_clearStage n m hm))).toIntLinearMap

def fixedMixed (b : Table S j D) (n m : ℕ) (hm : 0 < m) : Table (Stage S) j D :=
  b.compLinearMap (fun _ => stageProject n m hm)

def torsionWitness (a : Atom S) : Prop := ∃ t, a = .inl t

def baseValue : Atom S → S := Sum.elim id (fun _ => 0)

variable (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0)

def mixedCandidate (b : Table S j D) (n : ℕ) (a : Fin j → Atom S) (i : Fin j) : D :=
  readMixed b n (annihilator hS (baseValue (a i))) (annihilator_pos hS _) (fun k => atomValue (a k))

def mixedRaw (b : Table S j D) (n : ℕ) (a : Fin j → Atom S) : D :=
  if h : ∃ i, torsionWitness (a i) then mixedCandidate hS b n a h.choose else 0

theorem mixedRaw_as_candidate (b : Table S j D) (n : ℕ) (a : Fin j → Atom S)
    (i : Fin j) (hi : torsionWitness (a i)) :
    mixedRaw hS b n a = mixedCandidate hS b n a i := by
  unfold mixedRaw
  have h : ∃ i, torsionWitness (a i) := ⟨i,hi⟩
  rw [dite_eq_left h]
  obtain ⟨t,e⟩ := h.choose_spec
  obtain ⟨u,f⟩ := hi
  apply readMixed_same_stage b _ _ _ h.choose i (baseValue (a h.choose)) (baseValue (a i))
  · rw [e]; rfl
  · rw [f]; rfl
  · exact annihilator_kills hS _
  · exact annihilator_kills hS _

theorem mixedRaw_with (b : Table S j D) (n m : ℕ) (hm : 0 < m)
    (a : Fin j → Atom S) (i : Fin j) (t : S) (ha : a i = .inl t) (ht : m • t = 0) :
    mixedRaw hS b n a = fixedMixed b n m hm (fun k => atomValue (a k)) := by
  rw [mixedRaw_as_candidate hS b n a i ⟨t,ha⟩]
  apply readMixed_same_stage b _ hm _ i i (baseValue (a i)) t
  · rw [ha]; rfl
  · rw [ha]; rfl
  · exact annihilator_kills hS _
  · exact ht

theorem mixedRaw_lawful (b : Table S j D) (n : ℕ) : Lawful (mixedRaw hS b n) := by
  classical
  intro a i t u
  let N := max (clearStage n (annihilator hS (t+u)))
    (max (clearStage n (annihilator hS t)) (clearStage n (annihilator hS u)))
  let L : Stage S →ₗ[ℤ] S :=
    ((AddMonoidHom.fst S (Free S)).comp (stageMap S n N (by
      exact (le_clearStage n _ (annihilator_pos hS (t+u))).trans (le_max_left _ _)))).toIntLinearMap
  let f := b.compLinearMap (fun _ => L)
  have hf (s : S) (hs : clearStage n (annihilator hS s) ≤ N) :
      mixedRaw hS b n (Function.update a i (.inl s)) =
        f (Function.update (fun k => atomValue (a k)) i (baseIn S s)) := by
    rw [mixedRaw_with hS b n _ (annihilator_pos hS s) _ i s
      (Function.update_self _ _ _) (annihilator_kills hS s)]
    change readMixed b n _ (annihilator_pos hS s) _ = _
    rw [readMixed_late b _ hs _ i s (by rw [Function.update_self]; rfl) (annihilator_kills hS s)]
    change b (fun k => L (atomValue (Function.update a i (.inl s) k))) =
      b (fun k => L (Function.update (fun k => atomValue (a k)) i (baseIn S s) k))
    congr 1
    funext k
    congr 1
    by_cases hk : k=i
    · subst k; simp [atomValue]
    · simp [Function.update_of_ne hk]
  rw [hf _ (le_max_left _ _), hf _ ((le_max_left _ _).trans (le_max_right _ _)),
    hf _ ((le_max_right _ _).trans (le_max_right _ _)),map_add,f.map_update_add]

def mixedOnly (b : Table S j D) (n : ℕ) : Table (Stage S) j D :=
  extendAtoms (mixedRaw hS b n) (mixedRaw_lawful hS b n)

theorem mixedOnly_at (b : Table S j D) (n : ℕ) (a : Fin j → Atom S) :
    mixedOnly hS b n (fun i => atomValue (a i)) = mixedRaw hS b n a := extendAtoms_at _ _ _

theorem stagePart_base {a : Stage S} {s : S} (ha : a = baseIn S s) (x : Part a) :
    partAtom a x = .inl s := by
  subst a
  cases x with
  | none => rfl
  | some x =>
    have hm : x.val ∈ (0 : Free S).support := x.property
    simp at hm

theorem mixedOnly_with (b : Table S j D) (n m : ℕ) (hm : 0 < m)
    (a : Fin j → Stage S) (i : Fin j) (t : S) (ha : a i = baseIn S t) (ht : m • t = 0) :
    mixedOnly hS b n a = fixedMixed b n m hm a := by
  rw [stages_expansion (mixedOnly hS b n),stages_expansion (fixedMixed b n m hm)]
  apply Finset.sum_congr rfl
  intro x _
  rw [mixedOnly_at,mixedRaw_with hS b n m hm _ i t (stagePart_base ha (x i)) ht]

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.mixedOnly_with

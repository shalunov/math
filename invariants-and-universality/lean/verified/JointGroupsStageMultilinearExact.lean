module
public import JointGroupsMultiCyclicExact
public import JointGroupsArbitraryCyclicStagesExact
public import JointGroupsIntegerSystemExact

@[expose] public section
open scoped DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section StageTensor
variable {r : ℕ} {A : Fin r → Type u} {D : Type u} [∀ i, AddCommGroup (A i)] [AddCommGroup D]
variable (S : ∀ i, AdditiveStages (A i))

abbrev StageMulti := ∀ k, MultilinearMap ℤ (fun i => (S i).level k) D

theorem stage_tuple_eventual (x : ∀ i, A i) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i, x i ∈ (S i).level k := by
  exact finite_eventual_bound _ (fun i => by
    obtain ⟨n,hn⟩ := (S i).covers (x i)
    exact ⟨n,fun k hk => (S i).mono hk hn⟩)

def stageTuple {k : ℕ} (x : ∀ i, A i) (h : ∀ i, x i ∈ (S i).level k) :
    ∀ i, (S i).level k := fun i => ⟨x i,h i⟩

def evaluateStageTuple (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ) : D :=
  if h : ∀ i, x i ∈ (S i).level k then t k (stageTuple S x h) else 0

theorem evaluateStageTuple_in (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ)
    (hx : ∀ i, x i ∈ (S i).level k) :
    evaluateStageTuple S t x k = t k (stageTuple S x hx) :=
  dite_eq_left hx

theorem evaluateStageUpdate (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ)
    (hx : ∀ i, x i ∈ (S i).level k) (i : Fin r) (z : A i) (hz : z ∈ (S i).level k) :
    evaluateStageTuple S t (Function.update x i z) k =
      t k (Function.update (stageTuple S x hx) i ⟨z,hz⟩) := by
  have h (j : Fin r) : Function.update x i z j ∈ (S j).level k := by
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne he] using hx j
  rw [evaluateStageTuple_in S t _ k h]
  congr 1
  funext j
  apply Subtype.ext
  by_cases he : j = i
  · subst j
    simp only [stageTuple,Function.update_self]
  · simp only [stageTuple,Function.update_of_ne he]

def gluedStageMulti (t : StageMulti (D:=D) S) : MultilinearMap ℤ A (SequenceQuotient D) :=
  MultilinearMap.mk' (fun x => sequenceMk (evaluateStageTuple S t x))
    (fun x i a b => by
      rw [← map_add,sequenceMk_eq_iff]
      obtain ⟨N,hN⟩ := stage_tuple_eventual S x
      obtain ⟨n,hn⟩ := (S i).covers a
      obtain ⟨m,hm⟩ := (S i).covers b
      refine ⟨max (max N n) m,fun k hk => ?_⟩
      have hx := hN k ((le_max_left N n).trans ((le_max_left _ _).trans hk))
      have ha := (S i).mono ((le_max_right N n).trans ((le_max_left _ _).trans hk)) hn
      have hb := (S i).mono ((le_max_right _ _).trans hk) hm
      change evaluateStageTuple S t (Function.update x i (a+b)) k =
        evaluateStageTuple S t (Function.update x i a) k +
        evaluateStageTuple S t (Function.update x i b) k
      rw [evaluateStageUpdate S t x k hx i (a+b) ((S i).level k |>.add_mem ha hb),
        evaluateStageUpdate S t x k hx i a ha,evaluateStageUpdate S t x k hx i b hb]
      exact (t k).map_update_add (stageTuple S x hx) i ⟨a,ha⟩ ⟨b,hb⟩)
    (fun x i z a => by
      rw [← map_zsmul,sequenceMk_eq_iff]
      obtain ⟨N,hN⟩ := stage_tuple_eventual S x
      obtain ⟨n,hn⟩ := (S i).covers a
      refine ⟨max N n,fun k hk => ?_⟩
      have hx := hN k ((le_max_left N n).trans hk)
      have ha := (S i).mono ((le_max_right N n).trans hk) hn
      change evaluateStageTuple S t (Function.update x i (z • a)) k =
        z • evaluateStageTuple S t (Function.update x i a) k
      rw [evaluateStageUpdate S t x k hx i (z • a) ((S i).level k |>.zsmul_mem ha z),
        evaluateStageUpdate S t x k hx i a ha]
      exact (t k).map_update_smul (stageTuple S x hx) i z ⟨a,ha⟩)

theorem gluedStageMulti_on (t : StageMulti (D:=D) S) (x : ∀ i, A i) :
    gluedStageMulti S t x = sequenceMk (evaluateStageTuple S t x) := rfl

end StageTensor

#print axioms gluedStageMulti
end
end IU.Root.Ch17.JointGroups

module

public import Threshold

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

open Near

def eitherOf (s : Set (Set I)) : Set I :=
  if h : s.Nonempty then h.choose else ∅

lemma either_spec (s t : Set I) : eitherOf {s,t} = s ∨ eitherOf {s,t} = t := by
  have h : ({s,t} : Set (Set I)).Nonempty := ⟨s, by simp⟩
  have hx : eitherOf {s,t} ∈ ({s,t} : Set (Set I)) := by rw [eitherOf,dif_pos h]; exact h.choose_spec
  simpa using hx

def first (G : Graph I) (i : I) :=
  ∃ j, Missing G i j ∧ eitherOf {cls G i,cls G j} = cls G i

lemma first_iff (h : Missing G i j) :
    first G i ↔ eitherOf {cls G i,cls G j} = cls G i := by
  constructor
  · rintro ⟨x,hx,hy⟩
    rwa [Near.same (Near.fork h hx)]
  · exact fun h' => ⟨j,h,h'⟩

def side (G : Graph I) (i : I) : Fin 2 := if first G i then 0 else 1

lemma opposite [Fintype I] (hG : ∀ ε : ℝ, 0 < ε →
    ∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t < 2+ε)
    (h : Missing G i j) : side G i ≠ side G j := by
  have he := Near.apart hG h
  simp only [side,first_iff h,first_iff h.symm,Set.pair_comm (cls G j) (cls G i)]
  rcases either_spec (cls G i) (cls G j) with e | e
  · simp [e,he]
  · simp [e,Ne.symm he]

variable [Fintype I]
def cliqueCode (K : Type*) [Field K] (f : I → Fin 2) :
    (I → packets K 1) →ₗ[K] packets K 2 where
  toFun x a := ∑ j ∈ univ.filter (fun j => f j = a), x j 0
  map_add' x y := by ext a; simp [sum_add_distrib]
  map_smul' r x := by ext a; simp [Finset.mul_sum]

lemma clique_valid (K : Type*) [Field K] (f : I → Fin 2)
    (hf : ∀ {i j}, Missing G i j → f i ≠ f j) : Valid G (cliqueCode K f) := by
  intro i x y hxy hk
  let s := univ.filter (fun j => f j = f i)
  have hi : i ∈ s := by simp [s]
  have he : ∑ j ∈ s, x j 0 = ∑ j ∈ s, y j 0 := congrFun hxy (f i)
  have hs : ∑ j ∈ s.erase i, x j 0 = ∑ j ∈ s.erase i, y j 0 := by
    apply sum_congr rfl
    intro j hj
    have hh := mem_erase.mp hj
    have hn : G.knows i j := by
      by_contra hn
      exact hf ⟨Ne.symm hh.1,hn⟩ (mem_filter.mp hh.2).2.symm
    rw [hk _ hn]
  rw [← add_sum_erase s _ hi,← add_sum_erase s (fun j => y j 0) hi,hs] at he
  ext a
  rw [Subsingleton.elim a 0]
  exact add_right_cancel he

theorem threshold (hG : ∀ ε : ℝ, 0 < ε →
    ∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t < 2+ε) :
    ∃ f : I → Fin 2, (∀ i j, Missing G i j → f i ≠ f j) ∧
    ∀ (K : Type*) [Field K], Valid G (cliqueCode K f) := by
  exact ⟨side G,fun _ _ h => opposite hG h,fun K _ => clique_valid K _ (fun h => opposite hG h)⟩
end Index

#print axioms Index.threshold

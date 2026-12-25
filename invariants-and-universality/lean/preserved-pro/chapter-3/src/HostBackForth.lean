import HostStructures

namespace InvariantsUniversality.HomogeneousHost.Scott
open Function

/-- Even stages visit the domain and odd stages visit the codomain. -/
def Fair (a : Node) : Prop :=
  ∀ n < a.length, if n % 2 = 0 then n / 2 ∈ a.map Prod.fst else n / 2 ∈ a.map Prod.snd

def Step (M N : Diagram) (a b : Node) : Prop :=
  ∃ i j, a = (i,j) :: b ∧ Fair a ∧ Atomic M (a.map Prod.fst) N (a.map Prod.snd)

private theorem atomic_pair_eq {M N : Diagram} {a : Node}
    (h : Atomic M (a.map Prod.fst) N (a.map Prod.snd))
    {x y x' y' : ℕ} (p : (x,y) ∈ a) (q : (x',y') ∈ a) :
    x = x' ↔ y = y' := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp p
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp q
  simpa only [test, List.getElem?_map, hi, hj, Option.map_some, Option.some.injEq]
    using h (.inr (.inl (i,j)))

/-- A finite tuple of the limiting graph is read by one substitution into
the current node. A repeated argument can use the same position repeatedly. -/
private theorem positions {a : Node} {e : ℕ ≃ ℕ} (t : Word)
    (mem : ∀ x ∈ t, (x,e x) ∈ a) :
    ∃ w : Word, (∀ i ∈ w, i < a.length) ∧ w.map (atNum (a.map Prod.fst)) = t ∧
        w.map (atNum (a.map Prod.snd)) = t.map e := by
  induction t with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons x t ih =>
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (mem x (by simp))
    have entry : a[i]? = some (x,e x) := by rw [List.getElem?_eq_getElem hi,h]
    obtain ⟨w,valid,h₁,h₂⟩ := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    refine ⟨i :: w,?_,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h'
      · exact hi
      · exact valid j h'
    · rw [List.map_cons,h₁]
      simp [atNum,List.getElem?_map,entry]
    · rw [List.map_cons,h₂,List.map_cons]
      simp [atNum,List.getElem?_map,entry]

private theorem atomic_preserves {M N : Diagram} {a : Node} {e : ℕ ≃ ℕ}
    (h : Atomic M (a.map Prod.fst) N (a.map Prod.snd)) (t : Word)
    (mem : ∀ x ∈ t, (x,e x) ∈ a) : M t = N (t.map e) := by
  obtain ⟨w,valid,h₁,h₂⟩ := positions t mem
  funext n
  have agree := h (.inr (.inr (w,n)))
  simp only [test,List.length_map,h₁,h₂] at agree
  exact Bool.eq_iff_iff.mpr ⟨fun b => (agree.mp ⟨valid,b⟩).2,
    fun b => (agree.mpr ⟨valid,b⟩).2⟩

/-- The union of the nodes along a descending chain is a bijection because
of the equality probes and the schedule. Each relation query uses a single
node containing all pairs needed to evaluate the tuple. -/
theorem step_wf {M N : Diagram} (h : ¬ Isomorphic M N) : WellFounded (Step M N) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,chain⟩
  have length (n : ℕ) : n ≤ (f n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨i,j,hij,_⟩ := chain n
      rw [hij,List.length_cons]
      exact Nat.succ_le_succ ih
  have since {m n : ℕ} (le : m ≤ n) {p : ℕ × ℕ} (hp : p ∈ f (m+1)) :
      p ∈ f (n+1) := by
    induction n,le using Nat.le_induction with
    | base => exact hp
    | succ n _ ih =>
      obtain ⟨i,j,eq,_⟩ := chain (n+1)
      rw [eq]
      exact List.mem_cons_of_mem _ ih
  have fair (n : ℕ) : Fair (f (n+1)) := by
    obtain ⟨_,_,_,hf,_⟩ := chain n
    exact hf
  have good (n : ℕ) : Atomic M ((f (n+1)).map Prod.fst) N ((f (n+1)).map Prod.snd) := by
    obtain ⟨_,_,_,_,hg⟩ := chain n
    exact hg
  let R (x y : ℕ) := ∃ n : ℕ, (x,y) ∈ f (n+1)
  have graph {x y x' y' : ℕ} (p : R x y) (q : R x' y') : x = x' ↔ y = y' := by
    obtain ⟨m,hm⟩ := p
    obtain ⟨n,hn⟩ := q
    exact atomic_pair_eq (good (max m n))
      (since (le_max_left m n) hm) (since (le_max_right m n) hn)
  have left (x : ℕ) : ∃ y, R x y := by
    have a := fair (2*x) (2*x) (length (2*x+1))
    rw [ite_eq_left (by omega : 2*x % 2 = 0), show 2*x / 2 = x by omega] at a
    obtain ⟨⟨i,j⟩,mem,eq⟩ := List.mem_map.mp a
    change i = x at eq
    subst i
    exact ⟨j,2*x,mem⟩
  have right (y : ℕ) : ∃ x, R x y := by
    have b := fair (2*y+1) (2*y+1) (length (2*y+1+1))
    rw [ite_eq_right (by omega : (2*y+1) % 2 ≠ 0), show (2*y+1) / 2 = y by omega] at b
    obtain ⟨⟨i,j⟩,mem,eq⟩ := List.mem_map.mp b
    change j = y at eq
    subst j
    exact ⟨i,2*y+1,mem⟩
  choose g hg using left
  have bij : Bijective g := by
    refine ⟨fun x y he => (graph (hg x) (hg y)).mpr he,?_⟩
    intro y
    obtain ⟨x,hxy⟩ := right y
    exact ⟨x,(graph (hg x) hxy).mp rfl⟩
  let e := Equiv.ofBijective g bij
  have finite (t : Word) : ∃ n : ℕ, ∀ x ∈ t, (x,e x) ∈ f (n+1) := by
    induction t with
    | nil => exact ⟨0,by simp⟩
    | cons x t ih =>
      obtain ⟨m,hm⟩ := hg x
      obtain ⟨n,hn⟩ := ih
      refine ⟨max m n,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact since (le_max_left m n) hm
      · exact since (le_max_right m n) (hn y hy)
  apply h
  refine ⟨e,?_⟩
  intro t
  obtain ⟨n,mem⟩ := finite t
  exact atomic_preserves (good n) t mem

end InvariantsUniversality.HomogeneousHost.Scott

#print axioms InvariantsUniversality.HomogeneousHost.Scott.step_wf


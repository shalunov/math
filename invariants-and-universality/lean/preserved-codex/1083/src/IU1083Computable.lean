import IU1083Ground

/-! The actual computation relation is first-order on a transitive set.
The downward and recursion clauses initially range over all sets. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet
variable {M T F a b : Z} {n : ℕ}

theorem right_bound (h : pair a b ∈ F) : b ∈ children F :=
  mem_sUnion.mpr ⟨{a,b},mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩

theorem components (t : M.IsTransitive) (h : F ∈ M) (e : pair a b ∈ F) :
    a ∈ M ∧ b ∈ M := by
  have k := t.mem_trans (mem_pair.mpr (.inr rfl) : ({a,b} : Z) ∈ pair a b)
    (t.mem_trans e h)
  exact ⟨t.mem_trans (mem_pair.mpr (.inl rfl)) k,t.mem_trans (mem_pair.mpr (.inr rfl)) k⟩

namespace Represented

theorem pairMem (x y f : Fin n) :
    Represented (fun _ e => pair (e x) (e y) ∈ e f) := by
  have h : Represented (fun M e => ∃ z ∈ M, z = pair (e x) (e y) ∧ z ∈ e f) := by
    apply some
    exact (pairEq 0 x.succ y.succ).both (member 0 f.succ)
  exact h.change fun _ b _ he =>
    ⟨fun ⟨_,_,rfl,k⟩ => k,fun k => ⟨_,b.pair (he _) (he _),rfl,k⟩⟩

theorem existsIn (i : Fin n) {p : Z → Env n → Z → Prop}
    (u : Represented (fun M (e : Env (n+1)) => p M (Fin.tail e) (e 0))) :
    Represented (fun M e => ∃ x ∈ e i, p M e x) :=
  (some (p := fun M e x => x ∈ e i ∧ p M e x) ((member 0 i.succ).both u)).change
    fun _ b _ he => ⟨fun ⟨x,_,hx,k⟩ => ⟨x,hx,k⟩,fun ⟨x,hx,k⟩ =>
      ⟨x,b.trans.mem_trans hx (he i),hx,k⟩⟩

theorem allIn (i : Fin n) {p : Z → Env n → Z → Prop}
    (u : Represented (fun M (e : Env (n+1)) => p M (Fin.tail e) (e 0))) :
    Represented (fun M e => ∀ x ∈ e i, p M e x) :=
  (existsIn i (p := fun M e x => ¬p M e x) u.no).no.change (by simp)

end Represented

namespace Compute

def child (T a u : Z) : Prop := ∃ p ∈ T, pair u p ∈ a
def output (T a F z : Z) : Prop := ∃ u, child T a u ∧ pair u z ∈ F

theorem child_mem (t : M.IsTransitive) (ha : a ∈ M) {u} (h : child T a u) : u ∈ M := by
  obtain ⟨p,_,k⟩ := h
  exact (components t ha k).1

def relative (M T F : Z) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, pair a b ∈ F →
    (∀ u ∈ M, child T a u → ∃ v ∈ M, pair u v ∈ F) ∧
    ∀ z ∈ M, z ∈ b ↔ output T a F z

theorem absolute (t : M.IsTransitive) (hf : F ∈ M) :
    relative M T F ↔ Computation T F := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro a b e u p k hp
      obtain ⟨ha,hb⟩ := components t hf e
      obtain ⟨v,_,hv⟩ := (h a ha b hb e).1 u (components t ha k).1 ⟨p,hp,k⟩
      exact ⟨v,hv⟩
    · intro a b e z
      obtain ⟨ha,hb⟩ := components t hf e
      have k := (h a ha b hb e).2 z
      constructor
      · intro hz
        obtain ⟨u,⟨p,hp,hu⟩,he⟩ := (k (t.mem_trans hz hb)).mp hz
        exact ⟨u,p,hu,hp,he⟩
      · rintro ⟨u,p,hu,hp,he⟩
        exact (k (components t hf he).2).mpr ⟨u,⟨p,hp,hu⟩,he⟩
  · intro h a _ b _ e
    constructor
    · rintro u _ ⟨p,hp,hu⟩
      obtain ⟨v,hv⟩ := h.down _ _ e _ _ hu hp
      exact ⟨v,(components t hf hv).2,hv⟩
    · intro z _
      rw [h.step _ _ e]
      exact ⟨fun ⟨u,p,hu,hp,he⟩ => ⟨u,⟨p,hp,hu⟩,he⟩,
        fun ⟨u,⟨p,hp,hu⟩,he⟩ => ⟨u,p,hu,hp,he⟩⟩

open Represented

theorem child_def (t a u : Fin n) : Represented
    (fun _ e => child (e t) (e a) (e u)) := by
  unfold child
  apply existsIn
  apply pairMem

theorem output_def (t a f z : Fin n) : Represented
    (fun _ e => output (e t) (e a) (e f) (e z)) := by
  have h : Represented (fun M e => ∃ u ∈ M, child (e t) (e a) u ∧ pair u (e z) ∈ e f) := by
    apply Represented.some
    apply both
    · apply child_def
    · apply pairMem
  exact h.change fun _ b _ he => ⟨fun ⟨u,_,k,h⟩ => ⟨u,k,h⟩,fun ⟨u,k,h⟩ =>
    ⟨u,child_mem b.trans (he a) k,k,h⟩⟩

theorem computation_def (t f : Fin n) :
    Represented (fun _ e => Computation (e t) (e f)) := by
  suffices h : Represented (fun M e => relative M (e t) (e f)) from
    h.change fun _ b _ he => absolute b.trans (he _)
  unfold relative
  apply every
  apply every
  apply arr
  · apply pairMem
  apply both
  · apply every
    apply arr
    · apply child_def
    apply Represented.some
    apply pairMem
  apply every
  apply equiv
  · apply member
  · apply output_def

def Good (M T u F : Z) := Computation T F ∧ ∃ v ∈ M, pair u v ∈ F

theorem collected : ∀ᶠ M in finiteZFC, ∀ T ∈ M, ∀ X ∈ M, ∃ Y ∈ M,
    (∀ F ∈ Y, Computation T F) ∧
    ∀ u ∈ X, (∃ F ∈ M, Good M T u F) → ∃ F ∈ Y, Good M T u F := by
  have h : Represented (fun M (e : Env 3) => Good M (e 2) (e 1) (e 0)) := by
    unfold Good
    apply both
    · apply computation_def
    apply Represented.some
    apply pairMem
  filter_upwards [h.coll,(computation_def (n := 2) 1 0).sep] with M c s T ht X hx
  obtain ⟨Y,hy,k⟩ := c _ (nilIn.push ht) X hx
  have hs := s _ (nilIn.push ht) Y hy
  refine ⟨_,hs,fun F hf => (mem_sep.mp hf).2,fun u hu g => ?_⟩
  obtain ⟨F,hf,e⟩ := k u hu g
  exact ⟨F,mem_sep.mpr ⟨hf,e.1⟩,e⟩

theorem evaluated : ∀ᶠ M in finiteZFC, ∀ T ∈ M, ∀ a ∈ M, ∀ F ∈ M,
    ∃ b ∈ M, ∀ z, z ∈ b ↔ output T a F z := by
  filter_upwards [ground,(output_def (n := 4) 3 2 1 0).sep] with M g s T ht a ha F hf
  have h := s _ (((nilIn.push ht).push ha).push hf) _ (FO.child_mem hf g)
  refine ⟨_,h,fun z => mem_sep.trans ?_⟩
  exact ⟨fun p => p.2,fun p => ⟨right_bound p.choose_spec.2,p⟩⟩

end Compute
end IU1083.FO

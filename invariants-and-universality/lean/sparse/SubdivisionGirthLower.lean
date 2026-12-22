module

public import FiniteGraphGeometry

@[expose] public section
universe u
namespace IU.Root
variable {V : Type u}

def tri {A : Type u} (x y z : A) : Fin 3 → A :=
  Fin.cases x (Fin.cases y (fun _ => z))

@[simp] theorem tri0 {A : Type u} (x y z : A) : tri x y z 0 = x := rfl
@[simp] theorem tri1 {A : Type u} (x y z : A) : tri x y z 1 = y := rfl
@[simp] theorem tri2 {A : Type u} (x y z : A) : tri x y z 2 = z := rfl

theorem tri_inj {A : Type u} {x y z : A} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Function.Injective (tri x y z) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | simp_all [Ne.symm hxy,Ne.symm hyz,Ne.symm hxz]

namespace UniformSubdivision
open EdgeOrientation
variable {G : SimpleGraph V} {n m : ℕ}

/-- A single internal cycle vertex forces its entire corridor into the
cycle: each internal vertex has both its actual neighbors on the cycle. -/
theorem cycle_contains_segment (C : FinCycle (graph G n) m) (e : G.edgeSet)
    (i : Fin (n+1)) (hi : C.mem (.inr (e,i))) :
    ∀ k (hk : k ≤ n+2), C.mem (pointAt n e k hk) := by
  have hd (k : ℕ) (h₀ : 0 < k) (hL : k < n+2) :
      valency (graph G n) (pointAt n e k (by omega)) = 2 := by
    let j : Fin (n+1) := ⟨k-1,by omega⟩
    have hj : j.val+1 = k := by dsimp [j]; omega
    have he : pointAt n e k (by omega) = .inr (e,j) := by
      simpa only [hj] using at_inner n e j
    rw [he]
    exact mid_valency n e j
  have back (k : ℕ) (h₀ : 0 < k) (hL : k < n+2)
      (h : C.mem (pointAt n e k (by omega))) :
      C.mem (pointAt n e 1 (by omega)) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkn : k = 0
      · subst k; exact h
      · exact ih (by omega) (by omega)
          (C.degreeTwo_contains_star h (hd (k+1) (by omega) hL)
            (at_step n e k (by omega)).symm)
  have h1 : C.mem (pointAt n e 1 (by omega)) := by
    refine back (i.val+1) (by omega) (by omega) ?_
    rwa [at_inner]
  have h0 : C.mem (pointAt n e 0 (by omega)) :=
    C.degreeTwo_contains_star h1 (hd 1 (by omega) (by omega)) (at_step n e 0 (by omega)).symm
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k; exact h1
    · exact C.degreeTwo_contains_star (ih (by omega)) (hd k (by omega) (by omega))
        (at_step n e k (by omega))

private theorem old_edge_unique (x : V) (e : G.edgeSet) (i j : Fin (n+1))
    (hi : (graph G n).Adj (.inl x) (.inr (e,i)))
    (hj : (graph G n).Adj (.inl x) (.inr (e,j))) : i = j := by
  change (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n) at hi
  change (x = left e ∧ j.val = 0) ∨ (x = right e ∧ j.val = n) at hj
  apply Fin.ext
  rcases hi with ⟨hxi,hi⟩ | ⟨hxi,hi⟩ <;> rcases hj with ⟨hxj,hj⟩ | ⟨hxj,hj⟩
  · omega
  · exact (EdgeOrientation.ne e (hxi.symm.trans hxj)).elim
  · exact (EdgeOrientation.ne e (hxj.symm.trans hxi)).elim
  · omega

private theorem adj_old_mid_mem (x : V) (e : G.edgeSet) (i : Fin (n+1))
    (hi : (graph G n).Adj (.inl x) (.inr (e,i))) : x ∈ e.val := by
  apply EdgeOrientation.mem_iff.mpr
  change (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n) at hi
  exact hi.imp And.left And.left

private theorem another_edge_at_old (C : FinCycle (graph G n) m) (x : V) (e : G.edgeSet)
    (hx : C.mem (.inl x)) :
    ∃ (f : G.edgeSet) (i : Fin (n+1)), f ≠ e ∧ x ∈ f.val ∧ C.mem (.inr (f,i)) := by
  obtain ⟨a,b,hne,ha,hb,hxa,hxb⟩ := C.two_neighbors hx
  rcases a with (_|⟨f,i⟩)
  · exact hxa.elim
  rcases b with (_|⟨g,j⟩)
  · exact hxb.elim
  by_cases hf : f = e
  · subst f
    refine ⟨g,j,?_,adj_old_mid_mem x g j hxb,hb⟩
    intro hg
    subst g
    exact hne (by rw [old_edge_unique x e i j hxa hxb])
  · exact ⟨f,i,hf,adj_old_mid_mem x f i hxa,ha⟩

/-- A subdivided simple cycle has at least three different corridor tags
and three different original vertices. Counting these disjoint objects
suffices; no full decoding of the cyclic order is required. -/
theorem three_edges_and_old_on_cycle (C : FinCycle (graph G n) m) :
    ∃ (edges : Fin 3 ↪ G.edgeSet) (olds : Fin 3 ↪ V),
      (∀ k (i : Fin (n+1)), C.mem (.inr (edges k,i))) ∧
      (∀ k, C.mem (.inl (olds k))) := by
  have hm : 0 < m := (by decide : 0 < 3).trans_le C.three_le
  let zero : Fin m := ⟨0,hm⟩
  have firstmid : ∃ (e : G.edgeSet) (i : Fin (n+1)), C.mem (.inr (e,i)) := by
    have hx : C.mem (C.vert zero) := ⟨zero,rfl⟩
    cases he : C.vert zero with
    | inl x =>
      have h₁ := C.adj zero
      rw [he] at h₁
      cases hf : C.vert (nextFin zero) with
      | inl y => rw [hf] at h₁; exact h₁.elim
      | inr p =>
        obtain ⟨e,i⟩ := p
        exact ⟨e,i,nextFin zero,hf⟩
    | inr p =>
      obtain ⟨e,i⟩ := p
      exact ⟨e,i,zero,he⟩
  obtain ⟨e,i,hi⟩ := firstmid
  have he := cycle_contains_segment C e i hi
  have hl : C.mem (.inl (left e)) := by simpa only [at_zero] using he 0 (by omega)
  have hr : C.mem (.inl (right e)) := by simpa only [at_last] using he (n+2) (by omega)
  obtain ⟨f,j,hfe,haf,hf⟩ := another_edge_at_old C (left e) e hl
  obtain ⟨g,k,hge,hbg,hg⟩ := another_edge_at_old C (right e) e hr
  have hfg : f ≠ g := by
    intro hh
    subst g
    have heq := (Sym2.mem_and_mem_iff (EdgeOrientation.ne e)).mp ⟨haf,hbg⟩
    exact hfe (Subtype.ext (heq.trans (represent e).symm))
  let c := Sym2.Mem.other haf
  have hca : c ≠ left e := G.edge_other_ne f.property haf
  have hcb : c ≠ right e := by
    intro hc
    have heq : s(left e,c) = f.val := Sym2.other_spec haf
    rw [hc,← represent e] at heq
    exact hfe (Subtype.ext heq.symm)
  have hcf : c ∈ f.val := Sym2.other_mem haf
  have hfullf := cycle_contains_segment C f j hf
  have hfullg := cycle_contains_segment C g k hg
  have hc : C.mem (.inl c) := by
    rcases EdgeOrientation.mem_iff.mp hcf with hh | hh
    · simpa only [at_zero,← hh] using hfullf 0 (by omega)
    · simpa only [at_last,← hh] using hfullf (n+2) (by omega)
  refine ⟨⟨tri e f g,tri_inj hfe.symm hfg hge.symm⟩,
    ⟨tri (left e) (right e) c,tri_inj (EdgeOrientation.ne e) hcb.symm hca.symm⟩,?_,?_⟩
  · intro a t
    change C.mem (.inr (tri e f g a,t))
    fin_cases a
    · change C.mem (.inr (e,t))
      simpa only [at_inner] using he (t.val+1) (by omega)
    · change C.mem (.inr (f,t))
      simpa only [at_inner] using hfullf (t.val+1) (by omega)
    · change C.mem (.inr (g,t))
      simpa only [at_inner] using hfullg (t.val+1) (by omega)
  · intro a
    change C.mem (.inl (tri (left e) (right e) c a))
    fin_cases a
    · simpa using hl
    · simpa using hr
    · simpa using hc

theorem cycle_length_lower (C : FinCycle (graph G n) m) : 3 * (n+2) ≤ m := by
  classical
  obtain ⟨E,A,hE,hA⟩ := three_edges_and_old_on_cycle C
  let D := Fin 3 ⊕ (Fin 3 × Fin (n+1))
  let f : D ↪ UniformVertex G n := ⟨Sum.map A (Prod.map E id),
    Sum.map_injective.mpr ⟨A.injective,Prod.map_injective.mpr ⟨E.injective,Function.injective_id⟩⟩⟩
  have hf (x : D) : C.mem (f x) := by
    cases x with
    | inl a => exact hA a
    | inr p => exact hE p.1 p.2
  let code := fun x : D => (hf x).choose
  have he : Function.Injective code := by
    intro a b h
    apply f.injective
    exact ((hf a).choose_spec.symm.trans (congrArg C.vert h)).trans (hf b).choose_spec
  have hc := Fintype.card_le_of_injective code he
  change Fintype.card (Fin 3 ⊕ (Fin 3 × Fin (n+1))) ≤ Fintype.card (Fin m) at hc
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hc
  omega

#print axioms cycle_length_lower

end UniformSubdivision
end IU.Root

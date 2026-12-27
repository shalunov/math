import IU885Project

/-! A self-delimiting address for a piece, an output bit and a finite
input word. Each advance appends the next bit and a marker. Initial
addresses are even. All words have the internal length of the model. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k i r n w j s m v l z f g x y : M}

def Seed (k i w : M) := ∃ j, IsSucc k j ∧ Address (dbl M) j i w
def Append (r n v w : M) := ∃ u z t, edge (dbl M) v u ∧
  ((n ∈ₘ r ∧ IsSucc u z) ∨ (¬ n ∈ₘ r ∧ z = u)) ∧ edge (dbl M) z t ∧ IsSucc t w
def Paths (k i r g : M) := (∀ w, edge g ∅ₘ w → Seed k i w) ∧
  ∀ n j w, IsSucc n j → edge g j w → ∃ v, edge g n v ∧ Append r n v w
def Path (k i r n w : M) := ∃ g, Paths k i r g ∧ edge g n w

theorem rooted (p : Seed k i w) (r : M) : Path k i r ∅ₘ w := by
  let g := insertM (op ∅ₘ w) ∅ₘ
  have e (n v : M) (h : edge g n v) : n = ∅ₘ ∧ v = w :=
    op_inj (((add_spec _ _ _).mp (edge_iff.mp h)).resolve_left (zero _))
  refine ⟨g,⟨fun _ h => (e _ _ h).2.symm ▸ p,?_⟩,edge_iff.mpr ((add_spec _ _ _).mpr (.inr rfl))⟩
  intro n j v a h
  exact (succ_ne_zero n ((succ_eq a).symm.trans (e _ _ h).1)).elim

theorem advance (p : Path k i r n v) (a : Append r n v w) : Path k i r (succ n) w := by
  obtain ⟨g,h,u⟩ := p
  let g' := insertM (op (succ n) w) g
  have e (m x : M) : edge g' m x ↔ edge g m x ∨ m = succ n ∧ x = w := by
    rw [edge_iff,add_spec,edge_iff]
    exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  refine ⟨g',⟨?_,?_⟩,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro x l
    exact h.1 _ (((e _ _).mp l).resolve_right fun b => succ_ne_zero _ b.1.symm)
  · intro m j x b l
    rcases (e _ _).mp l with d|⟨q,rfl⟩
    · obtain ⟨y,t,p'⟩ := h.2 _ _ _ b d
      exact ⟨y,(e _ _).mpr (.inl t),p'⟩
    · obtain rfl := succ_inj ((succ_eq b).symm.trans q)
      exact ⟨_,(e _ _).mpr (.inl u),a⟩

theorem unroot (p : Path k i r ∅ₘ w) : Seed k i w := by
  obtain ⟨_,h,u⟩ := p
  exact h.1 _ u

theorem back (p : Path k i r (succ n) w) : ∃ v, Path k i r n v ∧ Append r n v w := by
  obtain ⟨g,h,u⟩ := p
  obtain ⟨v,t,a⟩ := h.2 _ _ _ (mem_succ _) u
  exact ⟨v,⟨g,h,t⟩,a⟩

theorem disjoint_start (p : Seed k i w) (a : Append r n v w) : False := by
  obtain ⟨j,b,h⟩ := p
  rw [succ_eq b] at h
  obtain ⟨_,_,e⟩ := address_back twice_graph h
  obtain ⟨_,_,_,_,_,q,t⟩ := a
  rw [succ_eq t] at e
  exact twice_graph.odd q e

theorem unappend (a : Append r n v w) (b : Append s m z w) :
    v = z ∧ (n ∈ₘ r ↔ m ∈ₘ s) := by
  obtain ⟨_,_,_,p,q,u,t⟩ := a
  obtain ⟨_,_,_,p',q',u',t'⟩ := b
  obtain rfl := succ_inj ((succ_eq t).symm.trans (succ_eq t'))
  obtain rfl := twice_graph.inj.2 _ _ _ u u'
  rcases q with ⟨i,h⟩|⟨i,h⟩ <;> rcases q' with ⟨j,g⟩|⟨j,g⟩
  · obtain rfl := succ_inj ((succ_eq h).symm.trans (succ_eq g))
    exact ⟨twice_graph.inj.2 _ _ _ p p',iff_of_true i j⟩
  · rw [← g,succ_eq h] at p'
    exact (twice_graph.odd p p').elim
  · rw [← h,succ_eq g] at p
    exact (twice_graph.odd p' p).elim
  · rw [← h,g] at p
    exact ⟨twice_graph.inj.2 _ _ _ p p',iff_of_false i j⟩

set_option maxHeartbeats 3800000 in
theorem path_inj (a : Path k i r n w) (b : Path l j s m w)
    (hn : n ∈ₘ ωₘ) (hm : m ∈ₘ ωₘ) :
    k = l ∧ i = j ∧ n = m ∧ Agree n r s := by
  suffices h : ∀ n, n ∈ₘ ωₘ → ∀ m w, m ∈ₘ ωₘ → Path k i r n w → Path l j s m w →
      k = l ∧ i = j ∧ n = m ∧ Agree n r s from h _ hn _ _ hm a b
  refine omega_induction (fun n => ∀ m w, m ∈ₘ ωₘ → Path k i r n w → Path l j s m w →
      k = l ∧ i = j ∧ n = m ∧ Agree n r s) (by iu884_formula) ?_ ?_
  · intro m w u p q
    rcases nat_cases _ u with rfl|⟨m,_,e⟩
    · obtain ⟨_,o,d⟩ := unroot p
      obtain ⟨_,t,z⟩ := unroot q
      obtain ⟨r',s'⟩ := address_inj twice_graph d z
      exact ⟨succ_inj ((succ_eq o).symm.trans (r'.trans (succ_eq t))),s',rfl,
        fun _ y => (zero _ y).elim⟩
    · rw [succ_eq e] at q
      obtain ⟨_,_,v⟩ := back q
      exact (disjoint_start (unroot p) v).elim
  intro n _ ih m w u p q
  obtain ⟨_,t,v⟩ := back p
  rcases nat_cases _ u with rfl|⟨m,h,e⟩
  · exact (disjoint_start (unroot q) v).elim
  rw [succ_eq e] at q ⊢
  obtain ⟨_,t',v'⟩ := back q
  obtain ⟨rfl,b'⟩ := unappend v v'
  obtain ⟨a',z',rfl,j'⟩ := ih _ _ h t t'
  refine ⟨a',z',rfl,fun i o => ?_⟩
  rcases (mem_succ _ _).mp o with h'|rfl
  · exact j' i h'
  · exact b'

end InvariantsUniversality.Internal884.Q885

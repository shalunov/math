module

public import UniformSubdivision

@[expose] public section
universe u
namespace IU.Root.UniformSubdivision
open EdgeOrientation
variable {V : Type u} {G : SimpleGraph V}

noncomputable def segmentWalk (n : ℕ) (e : G.edgeSet) (k : ℕ) :
    (d : ℕ) → (h : k+d ≤ n+2) →
    (graph G n).Walk (pointAt n e k (by omega)) (pointAt n e (k+d) h)
  | 0, _ => .nil
  | d+1, h => (segmentWalk n e k d (by omega)).concat (at_step n e (k+d) (by omega))

theorem segmentWalk_length (n : ℕ) (e : G.edgeSet) (k d : ℕ) (h : k+d ≤ n+2) :
    (segmentWalk n e k d h).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [segmentWalk, SimpleGraph.Walk.length_concat, ih]

theorem edist_le_on_edge (n : ℕ) {x y : V} (h : G.Adj x y) :
    (graph G n).edist (.inl x) (.inl y) ≤ ((n+2 : ℕ) : ℕ∞) := by
  let e := midpoint h
  have he : s(x,y) = s(left e,right e) := represent e
  have hp := (segmentWalk n e 0 (n+2) (by omega)).edist_le
  have h' : (graph G n).edist (.inl (left e)) (.inl (right e)) ≤ ((n+2 : ℕ) : ℕ∞) := by
    simpa only [Nat.zero_add,at_zero,at_last,segmentWalk_length] using hp
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa only [hx,hy] using h'
  · rw [hx,hy,SimpleGraph.edist_comm]
    exact h'

private noncomputable def scaled (n : ℕ) (x y : V) : ℕ∞ :=
  G.edist x y * ((n+2 : ℕ) : ℕ∞)

private theorem scaled_edge (n : ℕ) (x : V) {u v : V} (h : G.Adj u v) :
    scaled (G := G) n x v ≤ scaled (G := G) n x u + ((n+2 : ℕ) : ℕ∞) := by
  have ht : G.edist x v ≤ G.edist x u + 1 := by
    have he : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
    simpa only [he] using (@SimpleGraph.edist_triangle V G x u v)
  simpa [scaled,add_mul] using mul_le_mul' ht (le_refl (((n+2 : ℕ) : ℕ∞)))

private noncomputable def height (n : ℕ) (origin : V) : UniformVertex G n → ℕ∞
  | .inl y => scaled (G := G) n origin y
  | .inr (e,i) =>
    min (scaled (G := G) n origin (left e) + ((i.val+1 : ℕ) : ℕ∞))
      (scaled (G := G) n origin (right e) + ((n+2-(i.val+1) : ℕ) : ℕ∞))

private theorem height_at (n : ℕ) (x : V) (e : G.edgeSet) (k : ℕ) (hk : k ≤ n+2) :
    height (G := G) n x (pointAt n e k hk) =
      min (scaled (G := G) n x (left e) + (k : ℕ∞))
        (scaled (G := G) n x (right e) + ((n+2-k : ℕ) : ℕ∞)) := by
  by_cases h₀ : k = 0
  · subst k
    simp only [at_zero,height,Nat.cast_zero,add_zero,Nat.sub_zero]
    exact (min_eq_left (scaled_edge n x (adjacent e).symm)).symm
  · by_cases h₁ : k = n+2
    · subst k
      simp only [at_last,height,Nat.sub_self,Nat.cast_zero,add_zero]
      exact (min_eq_right (scaled_edge n x (adjacent e))).symm
    · unfold pointAt
      rw [dite_eq_right h₀,dite_eq_right h₁]
      change min (_ + ((k-1+1 : ℕ) : ℕ∞)) (_ + ((n+2-(k-1+1) : ℕ) : ℕ∞)) = _
      rw [show k-1+1 = k by omega]

private theorem min_add_one (a b : ℕ∞) : min a b + 1 = min (a+1) (b+1) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (add_le_add_left h 1)]
  · rw [min_eq_right h,min_eq_right (add_le_add_left h 1)]

private theorem height_step (n : ℕ) (x : V) (e : G.edgeSet) (k : ℕ) (hk : k < n+2) :
    (height (G := G) n x (pointAt n e (k+1) (by omega)) ≤
      height (G := G) n x (pointAt n e k (by omega))+1) ∧
    (height (G := G) n x (pointAt n e k (by omega)) ≤
      height (G := G) n x (pointAt n e (k+1) (by omega))+1) := by
  rw [height_at,height_at,min_add_one,min_add_one]
  have h₁ : ((k+1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by simp
  have h₂ : (((n+2-(k+1) : ℕ) : ℕ∞) + 1) = ((n+2-k : ℕ) : ℕ∞) := by
    change ((n+2-(k+1) : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) = _
    rw [← Nat.cast_add,show n+2-(k+1)+1 = n+2-k by omega]
  constructor <;> apply min_le_min
  · rw [h₁,add_assoc]
  · refine (add_le_add_right ?_ _).trans le_self_add
    exact_mod_cast (show n+2-(k+1) ≤ n+2-k by omega)
  · refine (add_le_add_right ?_ _).trans le_self_add
    exact_mod_cast (show k ≤ k+1 by omega)
  · rw [add_assoc,h₂]

private theorem height_adj (n : ℕ) (x : V) {a b : UniformVertex G n} (h : (graph G n).Adj a b) :
    height (G := G) n x b ≤ height (G := G) n x a + 1 := by
  rcases a with (_|⟨e,i⟩)
  · rcases b with (_|⟨e,i⟩)
    · exact h.elim
    · rcases (mid_neighbors n e i _).mp h.symm with he | he
      · rw [he,← at_inner n e i]
        exact (height_step n x e i.val (by omega)).1
      · rw [he,← at_inner n e i]
        exact (height_step n x e (i.val+1) (by omega)).2
  · rcases (mid_neighbors n e i _).mp h with he | he
    · rw [he,← at_inner n e i]
      exact (height_step n x e i.val (by omega)).2
    · rw [he,← at_inner n e i]
      exact (height_step n x e (i.val+1) (by omega)).1

/-- Exact scaling on old vertices for every finite positive length n+2.
The 1-Lipschitz height certifies the lower bound even in disconnected cases. -/
theorem edist_old (n : ℕ) (x y : V) :
    (graph G n).edist (.inl x) (.inl y) = G.edist x y * ((n+2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have hw {a b : V} (p : G.Walk a b) :
        (graph G n).edist (.inl a) (.inl b) ≤ (p.length : ℕ∞) * ((n+2 : ℕ) : ℕ∞) := by
      induction p with
      | nil => simp
      | @cons a b c hab q ih =>
        calc
          _ ≤ (graph G n).edist (.inl a) (.inl b) + (graph G n).edist (.inl b) (.inl c) :=
            SimpleGraph.edist_triangle
          _ ≤ ((n+2 : ℕ) : ℕ∞) + (q.length : ℕ∞) * ((n+2 : ℕ) : ℕ∞) :=
            add_le_add (edist_le_on_edge n hab) ih
          _ = _ := by simp [SimpleGraph.Walk.length_cons,Nat.cast_add,add_mul,add_comm]
    by_cases h : G.Reachable x y
    · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
      rw [← hp]
      exact hw p
    · rw [SimpleGraph.edist_eq_top_of_not_reachable h, ENat.top_mul (by simp)]
      exact le_top
  · exact rank_le_edist (height (G := G) n x) (x := .inl x) (y := .inl y)
      (by simp [height,scaled]) (fun {_ _} h => height_adj n x h)

theorem edist_iff_adj (n : ℕ) (x y : V) :
    (graph G n).edist (.inl x) (.inl y) = ((n+2 : ℕ) : ℕ∞) ↔ G.Adj x y := by
  rw [edist_old]
  constructor
  · intro h
    apply SimpleGraph.edist_eq_one_iff_adj.mp
    have ht : G.edist x y ≠ ⊤ := by
      intro htop
      rw [htop, ENat.top_mul (by simp)] at h
      exact ENat.natCast_ne_top _ h.symm
    have he := ENat.natCast_toNat ht
    rw [← he,← Nat.cast_mul] at h
    have hm₀ : (G.edist x y).toNat * (n+2) = n+2 := Nat.cast_injective h
    have hm : (G.edist x y).toNat * (n+2) = 1 * (n+2) := by simpa only [one_mul] using hm₀
    have h1 : (G.edist x y).toNat = 1 := Nat.eq_of_mul_eq_mul_right (by omega) hm
    simpa [h1] using he.symm
  · intro h
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr h, one_mul]

#print axioms segmentWalk_length
#print axioms edist_old
#print axioms edist_iff_adj

end IU.Root.UniformSubdivision

module

public import AnchorDistance

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V : Type u} {G : SimpleGraph V}

namespace EdgeOrientation

noncomputable def left (e : G.edgeSet) : V := (midpoint_repr e).choose
noncomputable def right (e : G.edgeSet) : V := (midpoint_repr e).choose_spec.choose

theorem adjacent (e : G.edgeSet) : G.Adj (left e) (right e) :=
  (midpoint_repr e).choose_spec.choose_spec.choose

theorem represent (e : G.edgeSet) : e.val = s(left e, right e) :=
  congrArg Subtype.val (midpoint_repr e).choose_spec.choose_spec.choose_spec

theorem mem_iff {e : G.edgeSet} {x : V} : x ∈ e.val ↔ x = left e ∨ x = right e := by
  rw [represent, Sym2.mem_iff]

theorem ne (e : G.edgeSet) : left e ≠ right e := (adjacent e).ne

end EdgeOrientation

/-- n+2 edges replace each original edge, with n+1 private inner vertices. -/
abbrev UniformVertex (G : SimpleGraph V) (n : ℕ) := V ⊕ (G.edgeSet × Fin (n+1))

namespace UniformSubdivision
open EdgeOrientation

noncomputable def adj (n : ℕ) : UniformVertex G n → UniformVertex G n → Prop
  | .inl x, .inr (e,i) | .inr (e,i), .inl x =>
      (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n)
  | .inr (e,i), .inr (f,j) => e = f ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .inl _, .inl _ => False

noncomputable def graph (G : SimpleGraph V) (n : ℕ) : SimpleGraph (UniformVertex G n) where
  Adj := adj n
  symm.symm := by
    rintro (x|⟨e,i⟩) (y|⟨f,j⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := by
    rintro (x|⟨e,i⟩) h
    · exact h
    · rcases h.2 with hi | hi <;> omega

def old (G : SimpleGraph V) (n : ℕ) : V ↪ UniformVertex G n := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

noncomputable def pointAt (n : ℕ) (e : G.edgeSet) (k : ℕ) (hk : k ≤ n+2) : UniformVertex G n :=
  if h₀ : k = 0 then .inl (left e)
  else if h₁ : k = n+2 then .inl (right e)
  else .inr (e,⟨k-1,by omega⟩)

@[simp] theorem at_zero (n : ℕ) (e : G.edgeSet) :
    pointAt n e 0 (by omega) = .inl (left e) := by simp [pointAt]

@[simp] theorem at_last (n : ℕ) (e : G.edgeSet) :
    pointAt n e (n+2) (by omega) = .inl (right e) := by simp [pointAt]

theorem at_inner (n : ℕ) (e : G.edgeSet) (i : Fin (n+1)) :
    pointAt n e (i.val+1) (by omega) = .inr (e,i) := by
  have h₀ : i.val+1 ≠ 0 := by omega
  have h : i.val+1 ≠ n+2 := by omega
  unfold pointAt
  rw [dite_eq_right h₀, dite_eq_right h]
  rfl

theorem at_step (n : ℕ) (e : G.edgeSet) (k : ℕ) (h : k < n+2) :
    (graph G n).Adj (pointAt n e k (by omega)) (pointAt n e (k+1) (by omega)) := by
  by_cases hz : k = 0
  · subst k
    simp [pointAt, graph, adj]
  · have hm : k ≠ n+2 := by omega
    by_cases hl : k+1 = n+2
    · simp only [pointAt, dite_eq_right hz, dite_eq_right hm, Nat.succ_ne_zero, dite_eq_left hl, graph, adj]
      exact Or.inr ⟨rfl, by change k-1 = n; omega⟩
    · simp only [pointAt, dite_eq_right hz, dite_eq_right hm, Nat.succ_ne_zero, dite_eq_right hl, graph, adj]
      exact ⟨rfl, Or.inl (by change (k-1)+1 = (k+1)-1; omega)⟩

theorem at_inj (n : ℕ) (e : G.edgeSet) {k l : ℕ} (hk : k ≤ n+2) (hl : l ≤ n+2)
    (he : pointAt n e k hk = pointAt n e l hl) : k = l := by
  by_cases h0 : k = 0 <;> by_cases h1 : l = 0
  · omega
  · by_cases ht : l = n+2
    · subst k; subst l
      have h := Sum.inl.inj (by simpa only [at_zero, at_last] using he)
      exact (EdgeOrientation.ne e h).elim
    · simp only [pointAt, dite_eq_left h0, dite_eq_right h1, dite_eq_right ht] at he
      cases he
  · by_cases ht : k = n+2
    · subst k; subst l
      have h := Sum.inl.inj (by simpa only [at_zero, at_last] using he)
      exact ((EdgeOrientation.ne e).symm h).elim
    · simp only [pointAt, dite_eq_right h0, dite_eq_left h1, dite_eq_right ht] at he
      cases he
  · by_cases h0t : k = n+2 <;> by_cases h1t : l = n+2
    · omega
    · simp only [pointAt, dite_eq_right h0, dite_eq_right h1, dite_eq_left h0t, dite_eq_right h1t] at he
      cases he
    · simp only [pointAt, dite_eq_right h0, dite_eq_right h1, dite_eq_right h0t, dite_eq_left h1t] at he
      cases he
    · simp only [pointAt, dite_eq_right h0, dite_eq_right h1, dite_eq_right h0t, dite_eq_right h1t] at he
      have he' := congrArg (fun a => a.2.val) (Sum.inr.inj he)
      change k - 1 = l - 1 at he'
      omega

/-- The only two neighbors of position i+1 are the preceding and following
points of its own segment. These can be original vertices at the ends. -/
theorem mid_neighbors (n : ℕ) (e : G.edgeSet) (i : Fin (n+1))
    (v : UniformVertex G n) :
    (graph G n).Adj (.inr (e,i)) v ↔
      v = pointAt n e i.val (by omega) ∨ v = pointAt n e (i.val+2) (by omega) := by
  constructor
  · rintro h
    cases v with
    | inl x =>
      change (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n) at h
      rcases h with ⟨rfl,h0⟩ | ⟨rfl,hn⟩
      · exact Or.inl (by simp [pointAt,h0])
      · exact Or.inr (by simp [pointAt,hn])
    | inr q =>
      rcases q with ⟨f,j⟩
      change e = f ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) at h
      obtain ⟨rfl,h⟩ := h
      rw [← at_inner n e j]
      rcases h with hr | hl
      · right
        congr 1
        omega
      · left
        congr 1
  · rintro (rfl|rfl)
    · rw [← at_inner n e i]
      exact (at_step n e i.val (by omega)).symm
    · rw [← at_inner n e i]
      exact at_step n e (i.val+1) (by omega)

theorem mid_valency (n : ℕ) (e : G.edgeSet) (i : Fin (n+1)) :
    valency (graph G n) (.inr (e,i)) = 2 := by
  apply Cardinal.mk_eq_two_iff.mpr
  let a := pointAt n e i.val (by omega)
  let b := pointAt n e (i.val+2) (by omega)
  have ha : (graph G n).Adj (.inr (e,i)) a :=
    (mid_neighbors n e i a).mpr (Or.inl rfl)
  have hb : (graph G n).Adj (.inr (e,i)) b :=
    (mid_neighbors n e i b).mpr (Or.inr rfl)
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_ , ?_⟩
  · intro h
    have hv := at_inj n e (by omega : i.val ≤ n+2) (by omega : i.val+2 ≤ n+2)
      (congrArg Subtype.val h)
    omega
  · ext v
    have hv := (mid_neighbors n e i v.val).mp v.property
    rcases hv with h | h
    · have ve : v = ⟨a,ha⟩ := Subtype.ext h
      simp [ve]
    · have ve : v = ⟨b,hb⟩ := Subtype.ext h
      simp [ve]

noncomputable def oldStep (n : ℕ) {x : V} (y : G.neighborSet x) : UniformVertex G n := by
  classical
  exact if x = left (midpoint y.property) then .inr (midpoint y.property,0)
    else .inr (midpoint y.property,⟨n,by omega⟩)

theorem oldStep_adj (n : ℕ) {x : V} (y : G.neighborSet x) :
    (graph G n).Adj (.inl x) (oldStep n y) := by
  classical
  let e := midpoint y.property
  have hx : x ∈ e.val := Sym2.mem_mk_left _ _
  have hx' := EdgeOrientation.mem_iff.mp hx
  change (graph G n).Adj (.inl x)
    (if x = left e then .inr (e,0) else .inr (e,⟨n,by omega⟩))
  split
  · rename_i h
    exact Or.inl ⟨h,rfl⟩
  · rename_i h
    exact Or.inr ⟨hx'.resolve_left h,rfl⟩

noncomputable def oldStar (n : ℕ) (x : V) :
    G.neighborSet x ≃ (graph G n).neighborSet (.inl x) := by
  classical
  apply Equiv.ofBijective (fun y => ⟨oldStep n y, oldStep_adj n y⟩)
  constructor
  · intro y z h
    have hh : oldStep n y = oldStep n z := congrArg Subtype.val h
    have he : midpoint y.property = midpoint z.property := by
      unfold oldStep at hh
      split at hh <;> split at hh <;> exact congrArg Prod.fst (Sum.inr.inj hh)
    have hh' : s(x,y.val) = s(x,z.val) := congrArg Subtype.val he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hh' with h | h
    · exact h.2
    · exact h.2.trans h.1
  · rintro ⟨(z|⟨e,i⟩),h⟩
    · exact h.elim
    · change (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n) at h
      obtain ⟨h,hi⟩ | ⟨h,hi⟩ := h
      · subst x
        have he : midpoint (EdgeOrientation.adjacent e) = e :=
          Subtype.ext (EdgeOrientation.represent e).symm
        have hi' : i = 0 := Fin.ext hi
        refine ⟨⟨right e,EdgeOrientation.adjacent e⟩,Subtype.ext ?_⟩
        simp [oldStep,he,hi']
      · subst x
        have he : midpoint (EdgeOrientation.adjacent e).symm = e := by
          apply Subtype.ext
          change s(right e,left e) = e.val
          rw [Sym2.eq_swap, EdgeOrientation.represent]
        have hi' : i = (⟨n,by omega⟩ : Fin (n+1)) := Fin.ext hi
        refine ⟨⟨left e,(EdgeOrientation.adjacent e).symm⟩,Subtype.ext ?_⟩
        simp [oldStep,he,hi', (EdgeOrientation.ne e).symm]

theorem old_valency (n : ℕ) (x : V) : valency (graph G n) (.inl x) = valency G x :=
  (Cardinal.mk_congr (oldStar n x)).symm

#print axioms at_step
#print axioms at_inj
#print axioms mid_valency
#print axioms old_valency

end UniformSubdivision
end IU.Root

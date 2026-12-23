module
public import BinaryOmissionTableExact
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGraph

open Cardinal Ordinal Set Order

def graphOfTwoAxisBits {L R : Type u} (A : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => A x y
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

theorem graphOfTwoAxisBits_bipartite {L R : Type u} (A : L → R → Prop) :
    (graphOfTwoAxisBits A).IsBipartite := by
  have h : (graphOfTwoAxisBits A).IsBipartiteWith
      (Set.range (Sum.inl : L → L ⊕ R)) (Set.range (Sum.inr : R → L ⊕ R)) := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      cases h
    · intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact False.elim h
        | inr y => exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      | inr x =>
        cases y with
        | inl y => exact Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
        | inr y => exact False.elim h
  exact h.isBipartite

theorem binary_host_omits_bipartite_graph {delta K : Cardinal.{u}}
    (hdelta : ℵ₀ ≤ delta) (hK : K = 2 ^ delta) (hsing : K.IsSingular)
    {H : Type u} (hH : #H = K) (R : H → H → Prop) :
    ∃ (V : Type u) (G : SimpleGraph V),
      #V = Order.succ K.ord.cof ∧ G.IsBipartite ∧
      ¬ ∃ f : V → H, ∀ x y, R (f x) (f y) ↔ G.Adj x y := by
  classical
  let mu := K.ord.cof
  let D := delta.ord.ToType
  let B := K.ord.ToType
  let T := (Order.succ mu).ord.ToType
  have hd : delta < mu := by
    unfold mu
    rw [hK]
    exact Cardinal.lt_cof_ord_power hdelta Cardinal.one_lt_two
  have hm : ℵ₀ ≤ mu := hdelta.trans hd.le
  have hB : #B = K := mk_ord_toType _
  have hD : #D = delta := mk_ord_toType _
  have hT : #T = Order.succ mu := mk_ord_toType _
  let codes : B ≃ H := (Cardinal.eq.mp (hB.trans hH.symm)).some
  let bits : B ≃ (D → Bool) := (Cardinal.eq.mp (by
    rw [hB, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_uzero, hD, hK]
    )).some
  let seq : (D → B) ≃ B := (Cardinal.eq.mp (by
    simp only [Cardinal.mk_arrow, Cardinal.lift_id, hB, hD, hK, ← Cardinal.power_mul,
      Cardinal.mul_eq_max hdelta hdelta, max_self])).some
  let F (a b : B) : B := bits.symm (fun j => decide (R (codes (seq.symm a j)) (codes b)))
  obtain ⟨A, hA⟩ := exists_omitted_square_table hsing.aleph0_le hm F
  let M (r : D × T) (y : T) : Prop := bits (A r.2 y) r.1 = true
  refine ⟨(D × T) ⊕ T, graphOfTwoAxisBits M, ?_, graphOfTwoAxisBits_bipartite M, ?_⟩
  · simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_prod, hD, hT]
    rw [Cardinal.mul_eq_right (hm.trans (le_succ _)) (hd.le.trans (le_succ _))
      ((aleph0_pos.trans_le hdelta).ne'), Cardinal.add_eq_max (hm.trans (le_succ _)), max_self]
  · rintro ⟨f, hf⟩
    apply hA
    refine ⟨fun x => seq (fun j => codes.symm (f (.inl (j, x)))),
      fun y => codes.symm (f (.inr y)), fun x y => bits.injective ?_⟩
    funext j
    have hxy := hf (.inl (j, x)) (.inr y)
    change R (f (.inl (j, x))) (f (.inr y)) ↔ bits (A x y) j = true at hxy
    apply Bool.eq_iff_iff.mpr
    simp only [F, Equiv.apply_symm_apply, Equiv.symm_apply_apply, decide_eq_true_iff]
    exact hxy

end InvariantsUniversality.OmittedGraph

#print axioms InvariantsUniversality.OmittedGraph.binary_host_omits_bipartite_graph

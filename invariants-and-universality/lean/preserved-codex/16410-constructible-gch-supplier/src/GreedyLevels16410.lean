import GreedyRules16410
import LiteralLevel16410
import OrderBound16410
/-! Closure under all actual cylinder derivations and hence under the
literal successor operation. Both inductions are internal, the first in
the generated algebra and the second on the given model ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

open Readback
variable {i u v : M.obj} {lit : Literal M}

theorem Covers.cylinders (c : Covers M (grammar lit) U I A)
    (wi : M.sub M.omega I.val) (o : M.Ordinal i) (t : M.mem i I.val)
    (a : M.sub (L M i) A.val)
    (termsU : M.sub (terms M (L M i)) U.val)
    (algU : M.sub (alg M (L M i) (smallSeq M (L M i))) U.val)
    (termP : ∀ u v, M.mem u (terms M (L M i)) → M.mem v (terms M (L M i)) →
      M.mem (M.ordered u v) U.val)
    (algP : ∀ u v, M.mem u (alg M (L M i) (smallSeq M (L M i))) →
      M.mem v (alg M (L M i) (smallSeq M (L M i))) → M.mem (M.ordered u v) U.val) :
    M.sub (alg M (L M i) (smallSeq M (L M i))) A.val := by
  let S := smallSeq M (L M i)
  let R := alg M (L M i) S
  have nats : M.sub M.omega A.val := fun _ e => c.1 _ (wi _ e)
  have zero := nats _ M.laws.infinity.1.1
  have trm : M.sub (terms M (L M i)) A.val := by
    intro p m
    have b := termsU _ m
    rcases (terms_iff _ _ _).mp m with ⟨n,h,rfl⟩|⟨x,h,rfl⟩
    · exact c.pair zero (nats n h) b
    exact c.pair (nats _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)) (a x h) b
  let P := fun u => M.mem u R ∧ M.mem u A.val
  have d : DP (singleC M) P :=
    (DP.mem (DF.input M) (DF.const _ R)).both (DP.mem (DF.input M) (DF.const _ A.val))
  intro r m
  refine (Thin.alg_induct d ⟨empty_mem M _ _,zero⟩ ?_ ?_ ?_ m).2
  · intro w x y b e
    have l := atom_mem S w b e
    have g : GreedyOrder.binary lit (atOp M w) ∈ grammar lit := by
      cases w <;> simp only [grammar,List.mem_cons,true_or,or_true]
    exact ⟨l,c.binary (atOp M w) g o t (trm _ b) (trm _ e) (termP _ _ b e) (algU _ l)⟩
  · rintro x y ⟨b,s⟩ ⟨e,p⟩
    have l := imp_mem b e
    exact ⟨l,c.binary (imOp M) (by simp only [grammar,List.mem_cons,true_or,or_true])
      o t s p (algP _ _ b e) (algU _ l)⟩
  rintro x ⟨b,s⟩
  have l := quant_mem b
  exact ⟨l,c.binary (quOp M) (by simp only [grammar,List.mem_cons,true_or,or_true])
    o t s s (algP _ _ b b) (algU _ l)⟩

theorem complete_search (a : Obj M) (o : M.Ordinal a.val) :
    ∃ j r, Search M (grammar (test_litL M)) a j r := by
  let I := labels a
  have sub : M.sub a.val I.val := fun _ e => (join_iff _ _ M.omega _).mpr (.inl e)
  have wi : M.sub M.omega I.val := fun _ e => (join_iff _ a.val _ _).mpr (.inr e)
  obtain ⟨B,g,m,l,b,t,p⟩ := order_bound o (label_ord o) sub wi (by
    intro i r h e
    have j := inL_level (ord_mem o h)
    exact inL_down (alg_inL j (small_inL j)) e)
  refine search_exists _ o ⟨B,g,m,?_⟩
  intro U A d c
  let P := fun i => M.sub (nextLevel M (L M i)) A.val
  have defP : DP (singleC M) P :=
    DP.sub (nextLevel_df (L_df (DF.input M))) (DF.const _ _)
  have all : ∀ i, M.mem i a.val → P i := by
    refine induct P defP o.1 ?_
    intro i h ih
    have oi := ord_mem o h
    have ai : M.sub (L M i) A.val := by
      intro x e
      obtain ⟨j,k,v⟩ := (mem_L oi _).mp e
      exact ih j k x v
    have cyl := c.cylinders wi oi (sub _ h) ai
      (fun _ e => d _ ((b i h).1 _ e)) (fun _ e => d _ ((b i h).2 _ e))
      (fun _ _ u v => d _ (t i _ _ h u v)) (fun _ _ u v => d _ (p i _ _ h u v))
    intro x e
    have xu := d _ (l _ ((mem_L o _).mpr ⟨i,h,e⟩))
    obtain ⟨R,w,rfl⟩ := (thin_next (small_adequate (inL_level oi))).mp e
    exact c.plot oi (sub _ h) (cyl _ w) xu
  intro x h
  obtain ⟨i,j,e⟩ := (mem_L o _).mp h
  exact all i j x e

theorem literal_order (M : ZFCModel.{0}) :
    ∃ rel : Obj M → Obj M → Obj M → Prop,
      (∀ i x y : Nat, Test M (fun s => rel (s i) (s x) (s y))) ∧
      (∀ i : Obj M, M.Ordinal i.val → ∃ r : Obj M, IWOrder M (L M i.val) r.val ∧
        ∀ x y : Obj M, hit M r x y ↔ rel i x y) :=
  ⟨Local M (grammar (test_litL M)),local_test (test_litL M) _,fun i o =>
    local_order (test_litL M) (complete_search i o)⟩

end IU16410.Construct.GreedyOrder

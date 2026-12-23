module
public import Mathlib.SetTheory.Cardinal.Pigeonhole

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGraph

open Cardinal Ordinal Set Order

theorem exists_unbounded_singular_square_rank {mu : Cardinal.{u}} (hmu : ℵ₀ ≤ mu) :
    ∃ w : (Order.succ mu).ord.ToType → (Order.succ mu).ord.ToType → mu.ord.ToType,
      ∀ g h : (Order.succ mu).ord.ToType → mu.ord.ToType,
        ∃ x y, max (g x) (h y) < w x y := by
  classical
  let T := (Order.succ mu).ord.ToType
  let M := mu.ord.ToType
  have ht : #T = Order.succ mu := mk_ord_toType _
  have hm : #M = mu := mk_ord_toType _
  let _ : Nonempty M := Cardinal.mk_ne_zero_iff.mp (by rw [hm]; exact (aleph0_pos.trans_le hmu).ne')
  let _ : NoMaxOrder M := Cardinal.noMaxOrder hmu
  have hj (y : T) : Nonempty (Iio y ↪ M) := by
    apply (Cardinal.le_def _ _).mp
    have hy : #(Iio y) < #T := Cardinal.mk_Iio_lt y (by rw [ht]; exact (type_toType _).symm)
    rw [ht, lt_succ_iff] at hy
    exact hy.trans hm.symm.le
  let j (y : T) := (hj y).some
  let w (x y : T) : M := if h : x < y then j y ⟨x, h⟩ else Classical.choice ‹Nonempty M›
  refine ⟨w, ?_⟩
  intro g h
  have htr : (#T).ord.cof = Order.succ mu := by rw [ht, (isRegular_succ hmu).cof_ord]
  have htm : ℵ₀ ≤ #T := hmu.trans (ht.symm ▸ le_succ _)
  have hp : #(M × M) < (#T).ord.cof := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hm, Cardinal.mul_eq_max hmu hmu,
      max_self, htr]
    exact lt_succ _
  let f (x : T) := (g x, h x)
  obtain ⟨p, hp⟩ := Cardinal.infinite_pigeonhole f htm hp
  let Y := f ⁻¹' {p}
  have hY : #Y = Order.succ mu := hp.trans ht
  have fmu : Nonempty (M ↪ Y) := (Cardinal.le_def _ _).mp (by rw [hm, hY]; exact le_succ _)
  let e := fmu.some
  let R := (Order.succ mu).ord
  let b := ⨆ i : M, (typein (α := T) (· < ·) (e i).val) + 1
  have hb : b < R := Ordinal.iSup_add_one_lt_of_lt_cof
    (by rw [hm, show R.cof = Order.succ mu from (isRegular_succ hmu).cof_ord]; exact lt_succ _)
    (fun i : M => typein_lt_self (e i).val)
  let z : T := Ordinal.enum (α := T) (· < ·) ⟨b, by rw [show typeLT T = R from type_toType _]; exact hb⟩
  have hz : typein (α := T) (· < ·) z = b := Ordinal.typein_enum _ _
  have below (i : M) : (e i).val < z := by
    apply (Ordinal.typein_lt_typein (α := T) (· < ·)).mp
    rw [hz]
    exact (lt_add_one _).trans_le (Ordinal.le_iSup _ i)
  have hy : ∃ y : Y, z ≤ y.val := by
    by_contra! bad
    have hcards := Cardinal.mk_le_of_injective
      (f := fun y : Y => (⟨y.val, lt_of_not_ge (bad y)⟩ : Iio z))
      (fun a b eq => Subtype.ext (congrArg (fun z : Iio z => z.val) eq))
    have hc : #(Iio z) < #T := Cardinal.mk_Iio_lt z (by rw [ht]; exact (type_toType _).symm)
    exact (hcards.trans_lt hc).not_ge (ht.trans hY.symm).le
  obtain ⟨y, hy⟩ := hy
  have earlier (i : M) : (e i).val < y.val := (below i).trans_le hy
  let a (i : M) := j y.val ⟨(e i).val, earlier i⟩
  have hainj : Function.Injective a := fun _ _ eq =>
    e.injective (Subtype.ext (congrArg (fun x : Iio y.val => x.val) ((j y.val).injective eq)))
  obtain ⟨q, hq⟩ := exists_gt (max p.1 p.2)
  have hex : ∃ i : M, max p.1 p.2 < a i := by
    by_contra! no
    have hcards := Cardinal.mk_le_of_injective
      (f := fun i : M => (⟨a i, (no i).trans_lt hq⟩ : Iio q))
      (fun i i' eq => hainj (congrArg Subtype.val eq))
    exact (hcards.trans_lt (Cardinal.mk_Iio_lt q (by rw [hm]; exact (type_toType _).symm))).false
  obtain ⟨i, hi⟩ := hex
  have hg : g (e i).val = p.1 := congrArg Prod.fst (Set.mem_singleton_iff.mp (e i).property)
  have hh : h y.val = p.2 := congrArg Prod.snd (Set.mem_singleton_iff.mp y.property)
  refine ⟨(e i).val, y.val, ?_⟩
  rw [hg, hh]
  change _ < (if h : (e i).val < y.val then j y.val ⟨(e i).val, h⟩ else _)
  rw [dite_eq_left (earlier i)]
  exact hi

end InvariantsUniversality.OmittedGraph

#print axioms InvariantsUniversality.OmittedGraph.exists_unbounded_singular_square_rank

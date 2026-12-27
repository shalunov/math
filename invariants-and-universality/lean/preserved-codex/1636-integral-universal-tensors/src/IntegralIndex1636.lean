import IntegralSpace1636

/-! Additive groups of partitions, with exact localization at
each decided ground value. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}

theorem decideAt (x : Index A J) (hp : ⊥ < p) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ j, q ≤ x.piece j := Hosts.pick hp (le_top.trans x.total.ge)

theorem sameAt {x : Index A J} {i j : J} (hp : ⊥ < p)
    (hi : p ≤ x.piece i) (hj : p ≤ x.piece j) : i = j :=
  by_contra fun ne => hp.not_ge ((le_inf hi hj).trans (x.apart ne).le_bot)

theorem atOf {x y : Index A J} {i : J} (h : p ≤ x.agree y) (hi : p ≤ x.piece i) :
    p ≤ y.piece i := by
  rw [← Test.atom_at] at hi ⊢
  exact Test.trans (h.trans_eq (Index.agree_symm _ _)) hi

theorem agreeOf {x y : Index A J} {i : J} (hi : p ≤ x.piece i) (hj : p ≤ y.piece i) :
    p ≤ x.agree y := le_iSup_of_le i (le_inf hi hj)

theorem agreeAll {x y : Index A J}
    (h : ∀ p : A, ⊥ < p → ∃ q, ⊥ < q ∧ q ≤ p ∧ q ≤ x.agree y) : x = y :=
  (agree_eq_top_iff _ _).mp (top_unique (local_order fun p hp _ => h p hp))

scoped instance : Zero (Index A M) := ⟨Test.atom 0⟩
scoped instance : Add (Index A M) := ⟨fun x y => x.mix fun a => y.mix fun b => Test.atom (a+b)⟩
scoped instance : Neg (Index A M) := ⟨fun x => x.mix fun a => Test.atom (-a)⟩

variable {x y z t : Index A M} {a b : M}

theorem atomAt (a : J) : p ≤ (Test.atom a : Index A J).piece a := by
  rw [← Test.atom_at,Index.agree_self]; exact le_top

theorem zeroAt : p ≤ (0 : Index A M).piece 0 := atomAt 0

theorem addAt (hx : p ≤ x.piece a) (hy : p ≤ y.piece b) : p ≤ (x+y).piece (a+b) := by
  rw [← Test.atom_at]
  exact Test.trans (hx.trans (x.mix_at _ a)) (hy.trans (y.mix_at _ b))

theorem negAt (hx : p ≤ x.piece a) : p ≤ (-x).piece (-a) := by
  rw [← Test.atom_at]
  exact hx.trans (x.mix_at _ a)

scoped instance : AddCommGroup (Index A M) where
  zero_add x := by
    refine agreeAll fun p hp => ?_
    obtain ⟨q,hq,hqp,a,ha⟩ := decideAt x hp
    exact ⟨q,hq,hqp,agreeOf (addAt zeroAt ha) (by rwa [zero_add])⟩
  add_zero x := by
    refine agreeAll fun p hp => ?_
    obtain ⟨q,hq,hqp,a,ha⟩ := decideAt x hp
    exact ⟨q,hq,hqp,agreeOf (addAt ha zeroAt) (by rwa [add_zero])⟩
  add_comm x y := by
    refine agreeAll fun p hp => ?_
    obtain ⟨q,hq,hqp,a,ha⟩ := decideAt x hp
    obtain ⟨r,hr,hrq,b,hb⟩ := decideAt y hq
    exact ⟨r,hr,hrq.trans hqp,agreeOf (addAt (hrq.trans ha) hb)
      (by rw [add_comm];exact addAt hb (hrq.trans ha))⟩
  add_assoc x y z := by
    refine agreeAll fun p hp => ?_
    obtain ⟨q,hq,hqp,a,ha⟩ := decideAt x hp
    obtain ⟨r,hr,hrq,b,hb⟩ := decideAt y hq
    obtain ⟨s,hs,hsr,c,hc⟩ := decideAt z hr
    have hx := hsr.trans (hrq.trans ha)
    have hy := hsr.trans hb
    exact ⟨s,hs,hsr.trans (hrq.trans hqp),agreeOf (addAt (addAt hx hy) hc)
      (by rw [add_assoc];exact addAt hx (addAt hy hc))⟩
  neg_add_cancel x := by
    refine agreeAll fun p hp => ?_
    obtain ⟨q,hq,hqp,a,ha⟩ := decideAt x hp
    exact ⟨q,hq,hqp,agreeOf (addAt (negAt ha) ha) (by rw [neg_add_cancel];exact zeroAt)⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

def discrete (A M : Type) [CompleteBooleanAlgebra A] [AddCommGroup M] : Space A (Index A M) where
  eq := Index.agree
  refl := le_top.trans (Index.agree_self _).ge
  symm := fun h => h.trans_eq (Index.agree_symm _ _)
  trans := Test.trans
  add := by
    intro p x y z t h g
    refine local_order fun q hq hqp => ?_
    obtain ⟨r,hr,hrq,a,ha⟩ := decideAt x hq
    obtain ⟨s,hs,hsr,b,hb⟩ := decideAt z hr
    have hsp := hsr.trans (hrq.trans hqp)
    exact ⟨s,hs,hsr.trans hrq,agreeOf (addAt (hsr.trans ha) hb)
      (addAt (atOf (hsp.trans h) (hsr.trans ha)) (atOf (hsp.trans g) hb))⟩
  mix := Index.mix
  atMix := Index.mix_at

theorem scaleAt (hx : p ≤ x.piece a) (k : ℤ) : p ≤ (k • x).piece (k • a) := by
  have hn (n : ℕ) : p ≤ (n • x).piece (n • a) := by
    induction n with
    | zero => rw [zero_smul,zero_smul];exact zeroAt
    | succ n ih => rw [succ_nsmul,succ_nsmul];exact addAt ih hx
  cases k with
  | ofNat n =>
    change p ≤ ((n : ℤ) • x).piece ((n : ℤ) • a)
    rw [natCast_zsmul,natCast_zsmul];exact hn n
  | negSucc n => simpa only [Int.negSucc_eq,← Nat.cast_succ,neg_smul,natCast_zsmul]
      using negAt (hn (n+1))

theorem evalAt {f : J → Index A M} {g : J → M} {u : Word J}
    (h : ∀ j ∈ u.support, p ≤ (f j).piece (g j)) : p ≤ (eval f u).piece (eval g u) := by
  induction u using Finsupp.induction with
  | zero => rw [map_zero,map_zero];exact zeroAt
  | single_add i k w hi hk ih =>
    rw [support_add_one hi hk] at h
    rw [map_add,map_add,eval_one,eval_one]
    exact addAt (scaleAt (h i (Finset.mem_insert_self ..)) k)
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end IU.Model1636.Integral

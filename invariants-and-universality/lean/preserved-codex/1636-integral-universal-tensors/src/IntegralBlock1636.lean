import IntegralIndex1636

/-! The same ground coordinate group at every stage. Each occurrence
keeps an immutable tag as well as a moving decoder label. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Cardinal
open scoped Classical
abbrev Cell := Key × V

def relations : AddSubgroup (Word Cell) where
  carrier := {u | ∀ j : Cell, (ord j.1 : ℤ) ∣ u j}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun {_ _} h g j => dvd_add (h j) (g j)
  neg_mem' := fun {_} h j => dvd_neg.mpr (h j)

abbrev Block := Word Cell ⧸ relations
def proj : Word Cell →+ Block := QuotientAddGroup.mk' relations
def unitCell (j : Cell) := proj (Finsupp.single j 1)

theorem block_eq {u v : Word Cell} :
    proj u = proj v ↔ ∀ j : Cell, (ord j.1 : ℤ) ∣ u j - v j :=
  QuotientAddGroup.eq_iff_sub_mem

theorem unitKilled (j : Cell) : (ord j.1 : ℤ) • unitCell j = 0 := by
  rw [unitCell,← map_zsmul,← map_zero proj,block_eq]
  intro k
  by_cases e : k = j
  · subst k;simp
  · simp [e]

def place (b : Key → V) : Key ↪ Cell := ⟨fun i => (i,b i),fun _ _ h => (Prod.mk.inj h).1⟩

theorem expand (b : Key → V) (u : Word Key) :
    eval (unitCell ∘ place b) u = proj (u.embDomain (place b)) := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add i k w _ _ ih =>
    rw [map_add,eval_one,ih,Finsupp.embDomain_add,map_add,Finsupp.embDomain_single]
    simp only [Function.comp_apply,unitCell,← map_zsmul]
    congr 2
    ext j
    simp [Finsupp.single_apply]

theorem expand_eq (b : Key → V) (u v : Word Key) :
    eval (unitCell ∘ place b) u = eval (unitCell ∘ place b) v ↔
    ∀ j : Key, (ord j : ℤ) ∣ u j - v j := by
  rw [expand,expand,block_eq]
  constructor
  · intro h j
    have he := h (place b j)
    rw [Finsupp.embDomain_apply_self,Finsupp.embDomain_apply_self] at he
    exact he
  · intro h k
    by_cases he : k ∈ Set.range (place b)
    · obtain ⟨i,rfl⟩ := he
      rw [Finsupp.embDomain_apply_self,Finsupp.embDomain_apply_self]
      exact h i
    rw [Finsupp.embDomain_of_notMem_range _ _ _ he,Finsupp.embDomain_of_notMem_range _ _ _ he,sub_zero]
    exact dvd_zero _

theorem vsize : #V = lam := mk_ord_toType _
theorem keysize : #Key = lam := by
  have hl := uncountable_lam.le
  have ht : #(V × ℕ) = lam := by
    rw [mk_prod,lift_id,lift_id,vsize,mk_nat,mul_comm,aleph0_mul_eq hl]
  simp only [Key,Sec.Pivot,Tag,mk_sum,lift_id,ht,mk_prod,vsize,mul_eq_self hl,add_eq_self hl]

theorem small : #Block ≤ #V := by
  have hc : #Cell = lam := by rw [Cell,mk_prod,lift_id,lift_id,vsize,keysize,mul_eq_self uncountable_lam.le]
  let _ : Infinite Cell := infinite_iff.mpr (uncountable_lam.le.trans_eq hc.symm)
  refine mk_quotient_le.trans ?_
  rw [mk_finsupp_of_infinite,hc,mk_int,vsize]
  exact max_le le_rfl uncountable_lam.le

variable {A : Type} [CompleteBooleanAlgebra A] {p : A}

theorem decideMany (f : Key → Pt A) (hp : ⊥ < p) (s : Finset Key) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ b : Key → V, ∀ j ∈ s, q ≤ (f j).piece (b j) := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨v⟩ : Nonempty V := mk_ne_zero_iff.mp (vsize.trans_ne (aleph0_pos.trans uncountable_lam).ne')
    exact ⟨p,hp,le_rfl,fun _ => v,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,hrp,b,hb⟩ := ih
    obtain ⟨q,hq,hqr,v,hv⟩ := decideAt (f i) hr
    refine ⟨q,hq,hqr.trans hrp,Function.update b i v,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j;simpa only [Function.update_self] using hv
    rw [Function.update_of_ne he]
    exact hqr.trans (hb j ((Finset.mem_insert.mp hj).resolve_left he))

abbrev Part (A : Type) [CompleteBooleanAlgebra A] := Index A Block
def atomGen (f : Key → Pt A) (j : Key) : Part A :=
  (f j).mix fun v => Test.atom (unitCell (j,v))

theorem atom_at {f : Key → Pt A} {j : Key} {v : V} (h : p ≤ (f j).piece v) :
    p ≤ (atomGen f j).piece (unitCell (j,v)) := by
  rw [← Test.atom_at]
  exact h.trans ((f j).mix_at _ v)

theorem coord_eq (f : Key → Pt A) (hp : ⊥ < p) (u v : Word Key) :
    p ≤ (eval (atomGen f) u).agree (eval (atomGen f) v) ↔
    ∀ j : Key, (ord j : ℤ) ∣ u j - v j := by
  have aux (r : A) (hr : ⊥ < r) :
      ∃ q, ⊥ < q ∧ q ≤ r ∧ ∃ b : Key → V,
        q ≤ (eval (atomGen f) u).piece (eval (unitCell ∘ place b) u) ∧
        q ≤ (eval (atomGen f) v).piece (eval (unitCell ∘ place b) v) := by
    obtain ⟨q,hq,hqr,b,hb⟩ := decideMany f hr (u.support ∪ v.support)
    exact ⟨q,hq,hqr,b,evalAt (fun j hj => atom_at (hb j (Finset.mem_union_left _ hj))),
      evalAt (fun j hj => atom_at (hb j (Finset.mem_union_right _ hj)))⟩
  constructor
  · intro h
    obtain ⟨q,hq,hqp,b,hu,hv⟩ := aux p hp
    exact (expand_eq b u v).mp (sameAt hq (atOf (hqp.trans h) hu) hv)
  · intro h
    refine local_order fun r hr _ => ?_
    obtain ⟨q,hq,hqr,b,hu,hv⟩ := aux r hr
    rw [(expand_eq b u v).mpr h] at hu
    exact ⟨q,hq,hqr,agreeOf hu hv⟩
end IU.Model1636.Integral

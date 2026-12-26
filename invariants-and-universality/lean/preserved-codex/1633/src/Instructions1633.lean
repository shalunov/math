import Pattern1633

/-! A finite, decided presentation of the ω-stage forcing. A negative
instruction at stage n is accompanied by its entire earlier witness.
The roster enumerates raw finite records, avoiding recursive types.
A raw record is read by the event that the generic contains its entries.
For valid records this is exactly the principal Boolean condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631
universe u
variable {I : Type u} {κ : Cardinal.{u}}

abbrev Bits (κ : Cardinal.{u}) := Finset ((Color κ × ℕ) × Bool)
abbrev Pos (I : Type u) := Finset (ℕ × ℕ × Cylinder I)
abbrev Neg (I : Type u) (κ : Cardinal.{u}) := Finset (ℕ × ℕ × (I → Color κ))

structure Record (I : Type u) (κ : Cardinal.{u}) where
  bits : Bits κ
  pos : Pos I
  neg : Neg I κ

namespace Record
instance : Preorder (Record I κ) where
  le p q := q.bits ⊆ p.bits ∧ q.pos ⊆ p.pos ∧ q.neg ⊆ p.neg
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩

def Before (p : Record I κ) (n : ℕ) : Prop :=
  (∀ a ∈ p.pos, a.1 < n) ∧ (∀ a ∈ p.neg, a.1 < n)

theorem bounded (p : Record I κ) : ∃ n, p.Before n := by
  classical
  obtain ⟨n, hn⟩ := ((p.pos.image Prod.fst) ∪ (p.neg.image Prod.fst)).exists_nat_subset_range
  exact ⟨n, fun _ h => Finset.mem_range.mp (hn (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ h))), fun _ h => Finset.mem_range.mp
    (hn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))⟩

private theorem fin_le {A : Type u} (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ) :
    #(Finset A) ≤ κ := by
  classical
  cases isEmpty_or_nonempty A with
  | inl he => rw [mk_eq_one]; exact one_lt_aleph0.le.trans hκ
  | inr he =>
    refine (mk_le_of_surjective List.toFinset_surjective).trans ?_
    rw [mk_list_eq_max_mk_aleph0]
    exact max_le ha hκ

private theorem prod_le {A D : Type u} (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ) (hd : #D ≤ κ) :
    #(A × D) ≤ κ := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hd).trans_eq (mul_eq_self hκ)

theorem size [Finite I] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    #(Record I κ) ≤ κ := by
  have hb : #(Bits κ) ≤ κ := by
    apply fin_le hκ
    simp only [mk_prod, lift_uzero, mk_bool, mk_nat, lift_aleph0, lift_ofNat,
      mk_ord_toType]
    exact (mul_le_mul' ((mul_le_mul' le_rfl hκ).trans_eq (mul_eq_self hκ))
      ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hκ)).trans_eq (mul_eq_self hκ)
  have hy : #(Pos I) ≤ κ := mk_le_aleph0_iff.2 inferInstance |>.trans hκ
  have hn : #(Neg I κ) ≤ κ := by
    apply fin_le hκ
    simp only [mk_prod, mk_arrow, lift_uzero, lift_id, mk_nat, lift_aleph0, mk_ord_toType]
    have ht := (power_le_power_left (a := κ) (aleph0_pos.trans_le hκ).ne'
      (mk_le_aleph0_iff.mpr (inferInstance : Countable I))).trans_eq hp
    exact (mul_le_mul' hκ ((mul_le_mul' hκ ht).trans_eq (mul_eq_self hκ))).trans_eq
      (mul_eq_self hκ)
  let f (r : Record I κ) := (r.bits, r.pos, r.neg)
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
    simp only [f, Prod.mk.injEq] at h
    rw [h.1,h.2.1,h.2.2]
  exact (mk_le_of_injective hf).trans (prod_le hκ hb (prod_le hκ hy hn))

theorem roster [Finite I] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ∃ e : Color κ → Option (Record I κ), Function.Surjective e := by
  have h : #(Option (Record I κ)) ≤ #(Color κ) := by
    rw [mk_option, mk_ord_toType]
    exact (add_le_add (size hκ hp) (one_lt_aleph0.le.trans hκ)).trans_eq (add_eq_self hκ)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨Function.invFun f, (Function.leftInverse_invFun f.injective).surjective⟩
end Record

variable {F : (I → Color κ) → Color κ} {e : Color κ → Option (Record I κ)}

def Contains (e : Color κ → Option (Record I κ)) (p : Record I κ) (n : ℕ)
    (a : Color κ) : Prop := ∃ q, e a = some q ∧ q.Before n ∧ p ≤ q

theorem Contains.mono {p q : Record I κ} {n : ℕ} {a : Color κ}
    (h : Contains e p n a) (hle : q ≤ p) : Contains e q n a := by
  obtain ⟨r, u, v, w⟩ := h
  exact ⟨r, u, v, hle.trans w⟩

def Avoid (s : Bits κ) (t : I → Color κ) (c : Cylinder I) : Prop :=
  ∃ i j b, (i,j,b) ∈ c ∧ ((t i,j),!b) ∈ s

theorem Avoid.mono {s r : Bits κ} {t : I → Color κ} {c : Cylinder I}
    (h : Avoid s t c) (hle : s ⊆ r) : Avoid r t c := by
  obtain ⟨i,j,b,hc,hb⟩ := h
  exact ⟨i,j,b,hc,hle hb⟩

structure Cond (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ)) where
  data : Record I κ
  func : ∀ a b c, (a,b) ∈ data.bits → (a,c) ∈ data.bits → b = c
  past : ∀ n m t, (n,m,t) ∈ data.neg → Contains e data n (F t)
  apart : ∀ n m t c, (n,m,t) ∈ data.neg → (n,m,c) ∈ data.pos → Avoid data.bits t c

namespace Cond
instance : Preorder (Cond F e) := Preorder.lift Cond.data
instance : Nonempty (Cond F e) :=
  ⟨⟨⟨∅,∅,∅⟩, by simp, by simp, by simp⟩⟩

theorem size [Finite I] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : #(Cond F e) ≤ κ := by
  have hinj : Function.Injective (Cond.data (F := F) (e := e)) := by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ h
    change a = b at h
    subst b
    rfl
  exact (mk_le_of_injective hinj).trans (Record.size hκ hp)

theorem compatible (p q : Cond F e) (h : p.data.pos = q.data.pos)
    (ha : ∀ a b c, (a,b) ∈ p.data.bits → (a,c) ∈ q.data.bits → b = c) :
    ∃ r, r ≤ p ∧ r ≤ q := by
  classical
  let d : Record I κ := ⟨p.data.bits ∪ q.data.bits, p.data.pos, p.data.neg ∪ q.data.neg⟩
  have h₁ : d ≤ p.data := ⟨Finset.subset_union_left, Finset.Subset.refl _, Finset.subset_union_left⟩
  have h₂ : d ≤ q.data := ⟨Finset.subset_union_right, h.ge, Finset.subset_union_right⟩
  refine ⟨⟨d, ?_, ?_, ?_⟩, h₁, h₂⟩
  · intro a b c hb hc
    rcases Finset.mem_union.mp hb with hb|hb <;> rcases Finset.mem_union.mp hc with hc|hc
    · exact p.func a b c hb hc
    · exact ha a b c hb hc
    · exact (ha a c b hc hb).symm
    · exact q.func a b c hb hc
  · intro n m t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact (p.past n m t ht).mono h₁
    · exact (q.past n m t ht).mono h₂
  · intro n m t c ht hc
    rcases Finset.mem_union.mp ht with ht|ht
    · exact (p.apart n m t c ht hc).mono h₁.1
    · exact (q.apart n m t c ht (h ▸ (show _ ∈ p.data.pos from hc))).mono h₂.1

end Cond
end IU1633

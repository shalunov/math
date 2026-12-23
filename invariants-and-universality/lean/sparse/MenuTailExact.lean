module
public import ValencyDiagonalCore
public import GraphAddressReadback

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.MenuTail
open IU.ValencyUpper
noncomputable section

structure Menu (X : Type u) (b : Cardinal.{u}) where
  items : Set X
  bound : Cardinal.mk items ≤ b

instance {X : Type u} [Preorder X] {b : Cardinal.{u}} : Preorder (Menu X b) where
  le S T := ∀ z ∈ S.items, ∃ y ∈ T.items, z ≤ y
  le_refl S z hz := ⟨z,hz,le_rfl⟩
  le_trans S T U hST hTU z hz := by
    obtain ⟨y,hy,hzy⟩ := hST z hz
    obtain ⟨w,hw,hyw⟩ := hTU y hy
    exact ⟨w,hw,hzy.trans hyw⟩

def empty {X : Type u} (b : Cardinal.{u}) : Menu X b := ⟨∅,by simp⟩
instance {X : Type u} {b : Cardinal.{u}} : Nonempty (Menu X b) := ⟨empty b⟩

def singleton {X : Type u} {b : Cardinal.{u}} (hb : 1 ≤ b) (x : X) : Menu X b :=
  ⟨{x},(Cardinal.mk_singleton x).trans_le hb⟩

theorem one_iff_cof {X : Type u} [Preorder X] {b : Cardinal.{u}} (hb : 1 ≤ b) :
    Order.cof (Menu X b) = 1 ↔ Order.cof X ≤ b := by
  rw [Order.cof_eq_one_iff,orderCof_le_iff_cofinalAt]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m.items,m.bound,fun x => hm (singleton hb x) x (Set.mem_singleton x)⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨⟨s,hs⟩,fun t x _ => h x⟩

def pool {X J : Type u} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (f : J → Menu X b) (hJ : Cardinal.mk J ≤ b) : Menu X b := by
  let d (x : Σ j : J, (f j).items) : X := x.2.val
  have hS : Cardinal.mk (Σ j : J, (f j).items) ≤ b := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ => b) (fun j => (f j).bound)).trans
      (by
        rw [Cardinal.sum_const']
        exact (mul_le_mul' hJ le_rfl).trans_eq (Cardinal.mul_eq_self hb))
  exact ⟨Set.range d,Cardinal.mk_range_le.trans hS⟩

theorem pool_dom {X J : Type u} [Preorder X] {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (f : J → Menu X b) (hJ : Cardinal.mk J ≤ b) (j : J) : f j ≤ pool hb f hJ := by
  intro z hz
  exact ⟨z,⟨⟨j,⟨z,hz⟩⟩,rfl⟩,le_rfl⟩

variable {I : Type u} (Q : I → Type u) [∀ i, Preorder (Q i)] (b : I → Cardinal.{u})

abbrev Product := ∀ i : I, Menu (Q i) (b i)

theorem product_one_iff (hb : ∀ i, 1 ≤ b i) :
    Order.cof (Product Q b) = 1 ↔ ∀ i, Order.cof (Q i) ≤ b i := by
  rw [Order.cof_eq_one_iff]
  constructor
  · rintro ⟨X,hX⟩ i
    apply (one_iff_cof (hb i)).mp
    apply Order.cof_eq_one_iff.mpr
    refine ⟨X i,fun Y => ?_⟩
    classical
    simpa using hX (Function.update X i Y) i
  · intro h
    let root i := (Order.cof_eq_one_iff.mp ((one_iff_cof (hb i)).mpr (h i))).choose
    exact ⟨root,fun Y i => (Order.cof_eq_one_iff.mp
      ((one_iff_cof (hb i)).mpr (h i))).choose_spec (Y i)⟩

theorem not_top_at_bad (i : I) (hb : 1 ≤ b i) (hbad : b i < Order.cof (Q i))
    (U : Menu (Q i) (b i)) : ∃ Y, ¬Y ≤ U := by
  by_contra! h
  exact hbad.not_ge ((one_iff_cof hb).mp (Order.cof_eq_one_iff.mpr ⟨U,h⟩))

theorem menu_diagonal {κ : Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i)
    (hbad : ∀ d < κ, ∃ i, d < b i ∧ b i < Order.cof (Q i)) :
    κ < Order.cof (Product Q b) := by
  classical
  by_contra! h
  obtain ⟨T,hT,hC⟩ := (orderCof_le_iff_cofinalAt κ).mp h
  obtain ⟨f⟩ : Nonempty (T ↪ κ.ord.ToType) :=
    (Cardinal.le_def T κ.ord.ToType).mp (hT.trans_eq (Cardinal.mk_ord_toType κ).symm)
  let J (i : I) := {x : T // (Ordinal.ToType.toOrd (f x)).val < (b i).ord}
  let M (i : I) (x : J i) := x.val.val i
  let U : Product Q b := fun i => pool (hb i) (M i) (mk_catalogueCut_le f (b i))
  let Y : Product Q b := fun i =>
    if h : b i < Order.cof (Q i) then
      (not_top_at_bad Q b i ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans (hb i)) h (U i)).choose
    else empty (b i)
  obtain ⟨t,ht,hY⟩ := hC Y
  let x : T := ⟨t,ht⟩
  let a := (Ordinal.ToType.toOrd (f x)).val
  obtain ⟨i,hai,hi⟩ := hbad a.card (Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f x)).property)
  let j : J i := ⟨x,Cardinal.lt_ord.mpr hai⟩
  have hin : t i ≤ U i := pool_dom (hb i) (M i) (mk_catalogueCut_le f (b i)) j
  have hy := (hY i).trans hin
  change Y i ≤ U i at hy
  simp only [Y,dite_eq_left hi] at hy
  exact (not_top_at_bad Q b i ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans (hb i)) hi (U i)).choose_spec hy

#print axioms one_iff_cof
#print axioms menu_diagonal

section Tail

variable (lower κ : Cardinal.{u})

abbrev Tail (k : Cardinal.{u}) := {i : I // k ≤ b i}
abbrev TailProduct (k : Cardinal.{u}) := Product (fun i : Tail b k => Q i.val) (fun i => b i.val)
abbrev Cutoff := {k : Cardinal.{u} // lower ≤ k ∧ k < κ}

def tailMinimum : Cardinal.{u} :=
  ⨅ k : Cutoff lower κ, Order.cof (TailProduct Q b k.val)

def EventuallySmall : Prop :=
  ∃ k : Cutoff lower κ, ∀ i : Tail b k.val, Order.cof (Q i.val) ≤ b i.val

theorem tailMinimum_attained (h : lower < κ) :
    ∃ k : Cutoff lower κ, Order.cof (TailProduct Q b k.val) = tailMinimum Q b lower κ := by
  let _ : Nonempty (Cutoff lower κ) := ⟨⟨lower,le_rfl,h⟩⟩
  exact ciInf_mem (fun k : Cutoff lower κ => Order.cof (TailProduct Q b k.val))

theorem tailMinimum_one_le (h : lower < κ) : 1 ≤ tailMinimum Q b lower κ := by
  let _ : Nonempty (Cutoff lower κ) := ⟨⟨lower,le_rfl,h⟩⟩
  apply le_ciInf
  intro k
  exact Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero

theorem tailMinimum_one_iff (hl : lower < κ) (hb : ∀ i, ℵ₀ ≤ b i) :
    tailMinimum Q b lower κ = 1 ↔ EventuallySmall Q b lower κ := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := tailMinimum_attained Q b lower κ hl
    rw [h] at hk
    exact ⟨k,(product_one_iff _ _ (fun i : Tail b k.val => (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans
      (hb i.val))).mp hk⟩
  · rintro ⟨k,hk⟩
    have he := (product_one_iff _ _ (fun i : Tail b k.val => (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans
      (hb i.val))).mpr hk
    exact ((ciInf_le' (fun k : Cutoff lower κ => Order.cof (TailProduct Q b k.val)) k).trans_eq he).antisymm
      (tailMinimum_one_le Q b lower κ hl)

theorem tailMinimum_dichotomy (hκ : κ.IsSingular) (hl : lower < κ) (hb : ∀ i, ℵ₀ ≤ b i) :
    tailMinimum Q b lower κ = 1 ∨ κ < tailMinimum Q b lower κ := by
  classical
  by_cases hE : EventuallySmall Q b lower κ
  · exact Or.inl ((tailMinimum_one_iff Q b lower κ hl hb).mpr hE)
  · right
    obtain ⟨k,hk⟩ := tailMinimum_attained Q b lower κ hl
    rw [← hk]
    apply menu_diagonal (fun i : Tail b k.val => Q i.val) (fun i => b i.val) (fun i => hb i.val)
    intro d hd
    let t : Cutoff lower κ := ⟨max k.val (Order.succ d),k.property.1.trans (le_max_left _ _),
      max_lt k.property.2 (hκ.isSuccLimit.succ_lt hd)⟩
    have ht : ¬ ∀ i : Tail b t.val, Order.cof (Q i.val) ≤ b i.val := fun h => hE ⟨t,h⟩
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    exact ⟨⟨j.val,(le_max_left _ _).trans j.property⟩,
      (Order.lt_succ d).trans_le ((le_max_right _ _).trans j.property),hj⟩

/-- The λ choices of proposed roots per graph host disappear from the
minimum, including when finite budgets are tried. -/
theorem absorb_root_contexts (hκ : κ.IsSingular) (hl : lower < κ) (hb : ∀ i, ℵ₀ ≤ b i)
    (q : Cardinal.{u}) (hp : 1 ≤ q) (h : tailMinimum Q b lower κ ≤ q * κ) :
    tailMinimum Q b lower κ ≤ q := by
  rcases tailMinimum_dichotomy Q b lower κ hκ hl hb with he|he
  · exact he.trans_le hp
  · by_contra! hq
    exact (Cardinal.mul_lt_of_lt (hκ.aleph0_le.trans he.le) hq he).not_ge h

#print axioms tailMinimum_one_iff
#print axioms tailMinimum_dichotomy
#print axioms absorb_root_contexts

end Tail

end
end IU.Root.BlockIncidence.MenuTail

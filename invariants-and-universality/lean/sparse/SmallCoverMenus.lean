module

public import SmallCovers

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- The output menu has at most b(i) choices in coordinate i, and the request
is not bounded by its total number of coordinates but by its union size. -/
abbrev SmallMenu (X I : Type u) (b : I → Cardinal.{u}) :=
  ∀ i : I, SmallSubset X (b i)

def SmallMenu.Covers {X I : Type u} {b : I → Cardinal.{u}}
    (S T : SmallMenu X I b) : Prop := ∀ i, (S i).val ⊆ (T i).val

def SmallMenu.Union {X I : Type u} {b : I → Cardinal.{u}} (S : SmallMenu X I b) : Set X :=
  ⋃ i, (S i).val

def SmallMenuCover (X I : Type u) (b : I → Cardinal.{u}) (ρ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (s : {S : SmallMenu X I b // Cardinal.mk S.Union ≤ ρ})
    (t : SmallMenu X I b) => s.val.Covers t) q

def GlobalSubsetCover (X : Type u) (ρ κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (s : SmallSubset X ρ) (t : SmallSubset X κ) => s.val ⊆ t.val) q

/-- The actual initial-segment injection, not just an arbitrary injection
between the cardinal representatives. -/
noncomputable def cardinalPrefix {b κ : Cardinal.{u}} (h : b ≤ κ) :
    b.ord.ToType ↪ κ.ord.ToType where
  toFun i := Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd i).val,
    (Ordinal.ToType.toOrd i).property.trans_le (Cardinal.ord_le_ord.mpr h)⟩
  inj' i j h := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact congrArg (fun s : Set.Iio κ.ord => s.val) ((Ordinal.ToType.mk (o := κ.ord)).injective h)

theorem mem_range_cardinalPrefix {b κ : Cardinal.{u}} (h : b ≤ κ)
    (x : κ.ord.ToType) (hx : (Ordinal.ToType.toOrd x).val < b.ord) :
    x ∈ Set.range (cardinalPrefix h) := by
  refine ⟨Ordinal.ToType.mk ⟨_,hx⟩,?_⟩
  change Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨_,hx⟩)).val,_⟩ = x
  apply (Ordinal.ToType.mk (o := κ.ord)).symm.injective
  rw [Ordinal.ToType.mk.symm_apply_apply]
  apply Subtype.ext
  exact congrArg (fun s : Set.Iio b.ord => s.val) (Ordinal.ToType.mk.symm_apply_apply _)

theorem prefixes_cover {I : Type u} {b : I → Cardinal.{u}} {κ : Cardinal.{u}}
    (h : ∀ i, b i ≤ κ) (hSup : (⨆ i, b i) = κ) (x : κ.ord.ToType) :
    ∃ i, x ∈ Set.range (cardinalPrefix (h i)) := by
  have hx : (Ordinal.ToType.toOrd x).val.card < κ :=
    Cardinal.lt_ord.mp (Ordinal.ToType.toOrd x).property
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (hx.trans_le hSup.ge)
  exact ⟨i,mem_range_cardinalPrefix (h i) x (Cardinal.lt_ord.mpr hi)⟩

/-- A request of size ≤ρ can be spread over the menu, without duplications
raising the cardinal of its union. -/
theorem global_cover_of_menu {X I : Type u} {b : I → Cardinal.{u}} {ρ κ q : Cardinal.{u}}
    (hω : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (hb : ∀ i, b i ≤ κ)
    (hSup : (⨆ i, b i) = κ) (hρ : ρ ≤ κ)
    (h : SmallMenuCover X I b ρ q) : GlobalSubsetCover X ρ κ q := by
  classical
  have Make (s : SmallSubset X ρ) :
      ∃ m : {S : SmallMenu X I b // Cardinal.mk S.Union ≤ ρ}, m.val.Union = s.val := by
    let f : s.val ↪ κ.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
      ((s.property.trans hρ).trans_eq (Cardinal.mk_ord_toType κ).symm))
    let m : SmallMenu X I b := fun i =>
      smallImage Subtype.val
        ⟨f ⁻¹' Set.range (cardinalPrefix (hb i)),by
          have hm := Cardinal.mk_preimage_of_injective f (Set.range (cardinalPrefix (hb i))) f.injective
          exact hm.trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType (b i)))⟩
    have he : m.Union = s.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
        exact y.property
      · intro hx
        obtain ⟨i,hi⟩ := prefixes_cover hb hSup (f ⟨x,hx⟩)
        exact Set.mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,hi,rfl⟩⟩
    exact ⟨⟨m,he ▸ s.property⟩,he⟩
  let read (t : SmallMenu X I b) : SmallSubset X κ :=
    ⟨t.Union,((Cardinal.mk_iUnion_le _).trans (mul_le_mul' hI
      (ciSup_le' fun i => (t i).property.trans (hb i)))).trans_eq (Cardinal.mul_eq_self hω)⟩
  refine cofinalAt_of_coding (S := fun (s : {S : SmallMenu X I b // Cardinal.mk S.Union ≤ ρ})
    (t : SmallMenu X I b) => s.val.Covers t)
    (fun s => (Make s).choose) read ?_ q h
  intro s t hs x hx
  have hx' : x ∈ (Make s).choose.val.Union := (Make s).choose_spec.symm ▸ hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
  exact Set.mem_iUnion.mpr ⟨i,hs i hi⟩

/-- Pull a small-cover catalog back through an injection. -/
theorem hasSmallCover_of_embedding {X Y : Type u} {r q : Cardinal.{u}}
    (f : X ↪ Y) (h : HasSmallCover Y r q) : HasSmallCover X r q :=
  cofinalAt_of_coding (S := fun (s t : SmallSubset Y r) => s.val ⊆ t.val)
    (smallImage f) (smallPreimage f)
    (fun _s _t hst x hx => hst ⟨x,hx,rfl⟩) q h

/-- For a fixed global packet, the cost of simultaneously thickening its
pieces in a countable menu is at most K, provided one local κ-pool costs K
and K is closed under countable powers. -/
theorem menu_cover_of_global {X I : Type u} {b : I → Cardinal.{u}}
    {ρ κ K q : Cardinal.{u}}
    (hKInf : ℵ₀ ≤ K) (hIq : Cardinal.mk I ≤ ℵ₀) (hpow : K ^ ℵ₀ = K)
    (hbudget : K ≤ q)
    (hLocal : ∀ i, HasSmallCover κ.ord.ToType (b i) K)
    (h : GlobalSubsetCover X ρ κ q) : SmallMenuCover X I b ρ q := by
  classical
  obtain ⟨A,hA,hAcov⟩ := h
  let f (a : A) : a.val.val ↪ κ.ord.ToType :=
    Classical.choice ((Cardinal.le_def _ _).mp ((a.val.property).trans_eq (Cardinal.mk_ord_toType κ).symm))
  choose J B hJ hB using fun (a : A) i =>
    hasSmallCover_iff_family.mp (hasSmallCover_of_embedding (f a) (hLocal i))
  let read (aj : Σ a : A, ∀ i, J a i) : SmallMenu X I b :=
    fun i => smallImage Subtype.val (B aj.1 i (aj.2 i))
  have hCard (a : A) : Cardinal.mk (∀ i, J a i) ≤ K := by
    calc
      Cardinal.mk (∀ i, J a i) ≤ K ^ Cardinal.mk I := by
        rw [Cardinal.mk_pi,← Cardinal.prod_const']
        exact Cardinal.prod_le_prod _ _ (hJ a)
      _ ≤ K ^ ℵ₀ := Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hKInf).ne' hIq
      _ = K := hpow
  refine ⟨Set.range read,Cardinal.mk_range_le.trans ?_,?_⟩
  · rw [Cardinal.mk_sigma]
    have he : q * q = q := Cardinal.mul_eq_self (hKInf.trans hbudget)
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hA
      (ciSup_le' fun a => (hCard a).trans hbudget))).trans_eq he
  · intro s
    obtain ⟨a,ha,hsa⟩ := hAcov ⟨s.val.Union,s.property⟩
    let aa : A := ⟨a,ha⟩
    choose j hj using fun i => hB aa i (smallPreimage ⟨Subtype.val,Subtype.val_injective⟩ (s.val i))
    refine ⟨read ⟨aa,j⟩,⟨⟨aa,j⟩,rfl⟩,fun i x hx => ?_⟩
    have hxa : x ∈ a.val := hsa (Set.mem_iUnion.mpr ⟨i,hx⟩)
    exact ⟨⟨x,hxa⟩,hj i hx,rfl⟩

/-- When K>κ, even singleton requests force K global packets. -/
theorem global_cover_budget_ge {X : Type u} {ρ κ q : Cardinal.{u}}
    (hρ : 1 ≤ ρ) (hω : ℵ₀ ≤ κ) (hX : κ < Cardinal.mk X)
    (h : GlobalSubsetCover X ρ κ q) : Cardinal.mk X ≤ q := by
  classical
  obtain ⟨A,hA,hC⟩ := h
  have hAll : (⋃ a : A, a.val.val) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a,ha,hxa⟩ := hC ⟨{x},(Cardinal.mk_singleton x).trans_le hρ⟩
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hxa (Set.mem_singleton _)⟩
  have hu : Cardinal.mk X ≤ q * κ := by
    rw [← Cardinal.mk_univ,← hAll]
    exact (Cardinal.mk_iUnion_le _).trans (mul_le_mul' hA (ciSup_le' fun a => a.val.property))
  by_contra! hq
  have hlt : q * κ < Cardinal.mk X := by
    calc
      q * κ ≤ (max q κ) * (max q κ) := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max q κ := Cardinal.mul_eq_self (hω.trans (le_max_right _ _))
      _ < Cardinal.mk X := max_lt hq hX
  exact hlt.not_ge hu

/-- Let κ be the supremum of the finite successor ladder from θ. For a
κ-sized packet, coordinate r is allowed any bound r≥θ. For K≥κ with
K to the countable power K, the number of coordinate choices is ≤K. -/
theorem finite_successor_sup_small_cover (θ κ r K : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (hr : θ ≤ r) (hK : κ ≤ K) (hpow : K ^ ℵ₀ = K)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) :
    HasSmallCover κ.ord.ToType r K := by
  let b : ULift.{u} ℕ → Cardinal.{u} := fun i => Order.succ^[i.down] θ
  have hb (i : ULift.{u} ℕ) : b i ≤ κ := by
    rw [← hSup]
    exact le_ciSup Cardinal.bddAbove_of_small i
  have hJ : Cardinal.mk (ULift.{u} ℕ) = ℵ₀ := by simp
  have h := hasSmallCover_of_union (fun i => cardinalPrefix (hb i)) (hθ.trans hr)
    (hJ.trans_le (hθ.trans hr))
    (fun i => hasSmallCover_mono ((hb i).trans hK)
      (small_covers_finite_successor θ hθ i.down r hr _ (Cardinal.mk_ord_toType (b i))))
    (prefixes_cover hb hSup)
  exact hasSmallCover_mono (by rw [hJ,hpow]) h

/-- The exact matching menu and global cover budgets, on the nontrivial
branch K>κ of Chapter 17, Lemma uni:val:reals. The two suprema are the
whole finite-successor ladder and any sufficiently late cofinal tail. -/
theorem finite_successor_menu_cover_iff (θ κ ρ K q : Cardinal.{u})
    (X I : Type u) (b : I → Cardinal.{u})
    (hθ : ℵ₀ ≤ θ) (hX : Cardinal.mk X = K) (hK : κ < K)
    (hρ : 1 ≤ ρ) (hρκ : ρ ≤ κ) (hIq : Cardinal.mk I ≤ ℵ₀)
    (hbmin : ∀ i, θ ≤ b i) (hb : ∀ i, b i ≤ κ)
    (hpow : K ^ ℵ₀ = K)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ)
    (hTail : (⨆ i, b i) = κ) :
    SmallMenuCover X I b ρ q ↔ GlobalSubsetCover X ρ κ q := by
  have hω : ℵ₀ ≤ κ := by
    rw [← hSup]
    exact hθ.trans (le_ciSup (f := fun i : ULift.{u} ℕ => Order.succ^[i.down] θ)
      Cardinal.bddAbove_of_small (ULift.up 0))
  constructor
  · exact global_cover_of_menu hω (hIq.trans hω) hb hTail hρκ
  · intro h
    refine menu_cover_of_global (hω.trans hK.le) hIq hpow
      (hX ▸ global_cover_budget_ge hρ hω (hX.symm ▸ hK) h)
      (fun i => finite_successor_sup_small_cover θ κ (b i) K hθ (hbmin i) hK.le hpow hSup) h

#print axioms global_cover_of_menu
#print axioms finite_successor_sup_small_cover
#print axioms finite_successor_menu_cover_iff

end IU.Root


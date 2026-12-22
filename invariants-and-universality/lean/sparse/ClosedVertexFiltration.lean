module

public import InvariantsAndUniversality.Universality.RootValency.RootDecoder
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper

open IU.Root

variable {V : Type u}

noncomputable def enum (A : Type u) (c : Cardinal.{u})
    (h : Cardinal.mk A ≤ c) : A ↪ c.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType c).symm))

noncomputable def address {A : Type u} {c : Cardinal.{u}}
    (e : A ↪ c.ord.ToType) (x : A) : Ordinal.{u} :=
  (Ordinal.ToType.toOrd (e x)).val

private theorem address_injective {A : Type u} {c : Cardinal.{u}} (e : A ↪ c.ord.ToType) :
    Function.Injective (address e) := by
  intro x y h
  exact e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext h))
  
private theorem address_lt {A : Type u} {c : Cardinal.{u}} (e : A ↪ c.ord.ToType) (x : A) :
    address e x < c.ord := (Ordinal.ToType.toOrd (e x)).property

private theorem mk_address_cut {A : Type u} {c : Cardinal.{u}}
    (e : A ↪ c.ord.ToType) (r : Cardinal.{u}) :
    Cardinal.mk {x : A | address e x < r.ord} ≤ r := by
  let f (x : {x : A | address e x < r.ord}) : r.ord.ToType := Ordinal.ToType.mk ⟨address e x.val, x.property⟩
  exact (Cardinal.mk_le_of_injective (f := f) (fun x y h =>
    Subtype.ext (address_injective e
      (congrArg (fun z : Set.Iio r.ord => z.val) (Ordinal.ToType.mk.injective h))))).trans_eq
      (Cardinal.mk_ord_toType r)

private theorem address_below_limit {p : Ordinal.{u}} {r k : Cardinal.{u}}
    (hr : Order.IsSuccLimit r) (hk : k < r) (hp : p < r.ord) :
    ∃ s, k ≤ s ∧ s < r ∧ p < s.ord := by
  have hpc : p.card < r := Cardinal.lt_ord.mp hp
  refine ⟨max k (Order.succ p.card),le_max_left _ _,max_lt hk (hr.succ_lt hpc),?_⟩
  exact Cardinal.lt_ord.mpr ((Order.lt_succ p.card).trans_le (le_max_right _ _))

/-- Fix a numbering of the whole graph and an exact-cardinal numbering
of the neighbor set of each vertex. -/
structure GraphEnumeration (G : SimpleGraph V) (κ : Cardinal.{u}) where
  vertex : V ↪ κ.ord.ToType
  neighbor : ∀ x : V, G.neighborSet x ↪ (valency G x).ord.ToType

noncomputable def graphEnumeration (G : SimpleGraph V) (κ : Cardinal.{u})
    (hV : Cardinal.mk V ≤ κ) : GraphEnumeration G κ :=
  ⟨enum V κ hV, fun x => enum (G.neighborSet x) (valency G x) le_rfl⟩

variable {G : SimpleGraph V} {κ : Cardinal.{u}}

noncomputable def seeds (E : GraphEnumeration G κ) (r : Cardinal.{u}) : Set V :=
  {x | address E.vertex x < r.ord}

noncomputable def clip (E : GraphEnumeration G κ) (r : Cardinal.{u}) (x : V) : Set V :=
  Subtype.val '' {y : G.neighborSet x | address (E.neighbor x) y < r.ord}

noncomputable def finiteStage (E : GraphEnumeration G κ) (r : Cardinal.{u}) : ℕ → Set V
  | 0 => seeds E r
  | n+1 => finiteStage E r n ∪ (⋃ x : finiteStage E r n, clip E r x.val)

/-- The actual finite-path closure, not a closure assumption. -/
noncomputable def filteredLevel (E : GraphEnumeration G κ) (r : Cardinal.{u}) : Set V :=
  ⋃ n : ℕ, finiteStage E r n

private theorem seeds_mono (E : GraphEnumeration G κ) {r s : Cardinal.{u}} (h : r ≤ s) :
    seeds E r ⊆ seeds E s :=
  fun _ hx => hx.trans_le (Cardinal.ord_le_ord.mpr h)

private theorem clip_mono (E : GraphEnumeration G κ) {r s : Cardinal.{u}} (h : r ≤ s) (x : V) :
    clip E r x ⊆ clip E s x := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,hy.trans_le (Cardinal.ord_le_ord.mpr h),rfl⟩

private theorem finiteStage_mono (E : GraphEnumeration G κ) {r s : Cardinal.{u}}
    (h : r ≤ s) : ∀ n, finiteStage E r n ⊆ finiteStage E s n := by
  intro n
  induction n with
  | zero => exact seeds_mono E h
  | succ n ih =>
    intro y hy
    change y ∈ finiteStage E r n ∪ (⋃ x : finiteStage E r n, clip E r x.val) at hy
    rcases hy with hy | hy
    · exact Or.inl (ih hy)
    · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x.val,ih x.property⟩,clip_mono E h x.val hx⟩)

theorem filteredLevel_mono (E : GraphEnumeration G κ) :
    Monotone (filteredLevel E) := by
  intro r s h y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨n,finiteStage_mono E h n hn⟩

private theorem mk_clip_le (E : GraphEnumeration G κ) (r : Cardinal.{u}) (x : V) :
    Cardinal.mk (clip E r x) ≤ r :=
  Cardinal.mk_image_le.trans (mk_address_cut (E.neighbor x) r)

private theorem mk_finiteStage_le (E : GraphEnumeration G κ) {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) :
    ∀ n, Cardinal.mk (finiteStage E r n) ≤ r := by
  intro n
  induction n with
  | zero => exact mk_address_cut E.vertex r
  | succ n ih =>
    have hUnion : Cardinal.mk (⋃ x : finiteStage E r n, clip E r x.val) ≤ r :=
      ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' ih (ciSup_le' fun x => mk_clip_le E r x.val))).trans_eq
        (Cardinal.mul_eq_self hr)
    exact (Cardinal.mk_union_le _ _).trans
      ((add_le_add ih hUnion).trans_eq (Cardinal.add_eq_self hr))

theorem mk_filteredLevel_le (E : GraphEnumeration G κ) {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) :
    Cardinal.mk (filteredLevel E r) ≤ r := by
  have hu : filteredLevel E r = ⋃ i : ULift.{u} ℕ, finiteStage E r i.down := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨ULift.up n,hn⟩
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n.down,hn⟩
  rw [hu]
  exact ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (by simpa using hr)
    (ciSup_le' fun n : ULift.{u} ℕ => mk_finiteStage_le E hr n.down))).trans_eq (Cardinal.mul_eq_self hr)

theorem filteredLevel_top (E : GraphEnumeration G κ) :
    filteredLevel E κ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨0,address_lt E.vertex x⟩

/-- The printed degree-closure condition: if the source fits the cutoff,
its whole star is included at that very level. -/
theorem filteredLevel_neighbor_closed (E : GraphEnumeration G κ)
    {r : Cardinal.{u}} {x y : V} (hx : x ∈ filteredLevel E r)
    (hd : valency G x ≤ r) (hxy : G.Adj x y) : y ∈ filteredLevel E r := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  let y' : G.neighborSet x := ⟨y,hxy⟩
  have hclip : y ∈ clip E r x :=
    ⟨y',(address_lt (E.neighbor x) y').trans_le (Cardinal.ord_le_ord.mpr hd),rfl⟩
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,hn⟩,hclip⟩)⟩

private theorem finiteStage_below_limit (E : GraphEnumeration G κ)
    {k r : Cardinal.{u}} (hr : Order.IsSuccLimit r) (hk : k < r) :
    ∀ n, ∀ x ∈ finiteStage E r n, ∃ s, k ≤ s ∧ s < r ∧ x ∈ finiteStage E s n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact address_below_limit hr hk hx
  | succ n ih =>
    intro y hy
    change y ∈ finiteStage E r n ∪ (⋃ x : finiteStage E r n, clip E r x.val) at hy
    rcases hy with hy | hy
    · obtain ⟨s,hks,hsr,hyS⟩ := ih y hy
      exact ⟨s,hks,hsr,Or.inl hyS⟩
    · obtain ⟨x,y',hy',rfl⟩ := Set.mem_iUnion.mp hy
      obtain ⟨s,hks,hsr,hxS⟩ := ih x.val x.property
      obtain ⟨t,_,htr,hyT⟩ := address_below_limit hr hk hy'
      let w := max s t
      have hxW := finiteStage_mono E (le_max_left s t) n hxS
      have hyW := hyT.trans_le (Cardinal.ord_le_ord.mpr (le_max_right s t))
      exact ⟨w,hks.trans (le_max_left _ _), max_lt hsr htr,
        Or.inr (Set.mem_iUnion.mpr ⟨⟨x.val,hxW⟩,⟨y',hyW,rfl⟩⟩)⟩

/-- Genuine continuity, for any limit cardinal and any smaller starting bound. -/
theorem filteredLevel_limit (E : GraphEnumeration G κ)
    {k r : Cardinal.{u}} (hr : Order.IsSuccLimit r) (hk : k < r) (x : V) :
    x ∈ filteredLevel E r ↔ ∃ s, k ≤ s ∧ s < r ∧ x ∈ filteredLevel E s := by
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s,hks,hsr,hs⟩ := finiteStage_below_limit E hr hk n x hn
    exact ⟨s,hks,hsr,Set.mem_iUnion.mpr ⟨n,hs⟩⟩
  · rintro ⟨s,_,hsr,hs⟩
    exact filteredLevel_mono E hsr.le hs

/-- Least scale at which x is present, starting at k. -/
noncomputable def firstEntry (E : GraphEnumeration G κ) (k : Cardinal.{u}) (x : V) :
    Cardinal.{u} := sInf {r | k ≤ r ∧ x ∈ filteredLevel E r}

theorem firstEntry_spec (E : GraphEnumeration G κ) {k : Cardinal.{u}} (hk : k ≤ κ) (x : V) :
    k ≤ firstEntry E k x ∧ x ∈ filteredLevel E (firstEntry E k x) := by
  apply csInf_mem (s := {r | k ≤ r ∧ x ∈ filteredLevel E r})
  exact ⟨κ,hk,by rw [filteredLevel_top]; exact Set.mem_univ _⟩

theorem firstEntry_le_iff (E : GraphEnumeration G κ) {k r : Cardinal.{u}}
    (hk : k ≤ κ) (hkr : k ≤ r) (x : V) :
    firstEntry E k x ≤ r ↔ x ∈ filteredLevel E r := by
  constructor
  · intro h
    exact filteredLevel_mono E h (firstEntry_spec E hk x).2
  · intro h
    exact csInf_le (OrderBot.bddBelow _) ⟨hkr,h⟩

theorem firstEntry_lt (E : GraphEnumeration G κ) {k : Cardinal.{u}}
    (hκ : Order.IsSuccLimit κ) (hk : k < κ) (x : V) :
    firstEntry E k x < κ := by
  have hx : x ∈ filteredLevel E κ := by rw [filteredLevel_top]; exact Set.mem_univ _
  obtain ⟨s,hks,hsκ,hs⟩ := (filteredLevel_limit E hκ hk x).mp hx
  exact ((firstEntry_le_iff E hk.le hks x).mpr hs).trans_lt hsκ

theorem firstEntry_mem_range_succ (E : GraphEnumeration G κ) {k p : Cardinal.{u}}
    (hk0 : ℵ₀ ≤ k) (hk : k < κ) (hkp : k = Order.succ p) (x : V) :
    firstEntry E k x ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u}) := by
  let b := firstEntry E k x
  obtain ⟨hkb,hxb⟩ := firstEntry_spec E hk.le x
  rcases lt_or_eq_of_le hkb with hlt | heq
  · rcases Order.isMin_or_mem_range_succ_or_isSuccLimit b with hmin | hs | hLim
    · exact False.elim ((Cardinal.aleph0_pos.trans_le (hk0.trans hkb)).ne' hmin.eq_bot)
    · exact hs
    · obtain ⟨t,hkt,htb,hxt⟩ := (filteredLevel_limit E hLim hlt x).mp hxb
      exact False.elim (htb.not_ge ((firstEntry_le_iff E hk.le hkt x).mpr hxt))
  · exact ⟨p,hkp.symm.trans heq⟩

/-- The address pruning invariant: a true edge to a later entry cannot
start at a point of smaller valency than that later entry. -/
theorem firstEntry_edge_bound (E : GraphEnumeration G κ) {k p : Cardinal.{u}}
    (hk0 : ℵ₀ ≤ k) (hk : k < κ) (hkp : k = Order.succ p)
    {x y : V} (hxy : G.Adj x y) (h : firstEntry E k x < firstEntry E k y) :
    firstEntry E k y ≤ valency G x := by
  by_contra! hd
  obtain ⟨d,hd'⟩ := firstEntry_mem_range_succ E hk0 hk hkp y
  have hxd : firstEntry E k x ≤ d := Order.le_of_lt_succ (h.trans_le hd'.symm.le)
  have hkd := (firstEntry_spec E hk.le x).1.trans hxd
  have hx := (firstEntry_le_iff E hk.le hkd x).mp hxd
  have hy := filteredLevel_neighbor_closed E hx (Order.le_of_lt_succ (hd.trans_le hd'.symm.le)) hxy
  have hyd := (firstEntry_le_iff E hk.le hkd y).mpr hy
  exact (Order.lt_succ d).not_ge (hd'.le.trans hyd)

#print axioms filteredLevel_neighbor_closed
#print axioms filteredLevel_limit
#print axioms firstEntry_edge_bound

end IU.ValencyUpper


import IU1772Pairs
/-! What transitivity implies for actual functions on the unchanged
ambient ordinal labels. This comparison does not identify internal
successors with ambient successors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open Cardinal Order EastonBV

def ord (a : Ordinal.{u}) : ZFSet.{u} := ZFSet.mk (ordPreset a)
def atOrd (a : Ordinal.{u}) (i : a.ToType) : ZFSet.{u} := ZFSet.mk (ordLabel a i)

theorem listed (a : Ordinal.{u}) (i : a.ToType) : atOrd a i ∈ ord a :=
  (Stage.ordinal_elements a _).mpr ⟨i,rfl⟩

theorem listed_inj (a : Ordinal.{u}) : Function.Injective (atOrd a) :=
  fun i j e => ordLabel_inj a i j (ZFSet.exact e)

theorem listed_lt (a : Ordinal.{u}) {i j : a.ToType} :
    atOrd a i ∈ atOrd a j ↔ i < j := by
  constructor
  · intro h
    by_contra! le
    rcases le.eq_or_lt with eq|lt
    · subst i
      exact ZFSet.mem_irrefl _ h
    · have e : j.toOrd.val < i.toOrd.val := Ordinal.ToType.mk.symm.strictMono lt
      exact ZFSet.mem_asymm h (ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt e))
  · intro lt
    have e : i.toOrd.val < j.toOrd.val := Ordinal.ToType.mk.symm.strictMono lt
    exact ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt e)

def Injects (X Y F : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc X Y F ∧ ∀ x x' y, ZFSet.pair x y ∈ F → ZFSet.pair x' y ∈ F → x = x'

def Cofinal (X Y F : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc X Y F ∧ ∀ y ∈ Y, ∃ x ∈ X, ∃ z ∈ Y, ZFSet.pair x z ∈ F ∧ (y = z ∨ y ∈ z)

def PowerObject (N X Y : ZFSet.{u}) : Prop :=
  Y ∈ N ∧ ∀ z ∈ N, z ∈ Y ↔ ∀ t ∈ N, t ∈ z → t ∈ X

theorem list_function {a b : Ordinal.{u}} {F : ZFSet.{u}}
    (h : ZFSet.IsFunc (ord a) (ord b) F) :
    ∃ f : a.ToType → b.ToType, ∀ i, ZFSet.pair (atOrd a i) (atOrd b (f i)) ∈ F := by
  have step (i : a.ToType) : ∃ j, ZFSet.pair (atOrd a i) (atOrd b j) ∈ F := by
    obtain ⟨w,hw,_⟩ := h.2 _ (listed a i)
    obtain ⟨j,rfl⟩ := (Stage.ordinal_elements b w).mp (ZFSet.pair_mem_prod.mp (h.1 hw)).2
    exact ⟨j,hw⟩
  exact Classical.axiomOfChoice step

theorem cardinal_bound {κ μ : Cardinal.{u}} {F : ZFSet.{u}}
    (h : Injects (ord κ.ord) (ord μ.ord) F) : κ ≤ μ := by
  obtain ⟨f,hf⟩ := list_function h.1
  have inj : Function.Injective f := by
    intro i j e
    apply listed_inj κ.ord
    have he := hf i
    rw [e] at he
    exact h.2 _ _ _ he (hf j)
  have le := mk_le_of_injective inj
  rwa [mk_ord_toType,mk_ord_toType] at le

theorem cof_bound {κ : Cardinal.{u}} {a : Ordinal.{u}} {F : ZFSet.{u}}
    (h : Cofinal (ord κ.ord) (ord a) F) : a.cof ≤ κ := by
  obtain ⟨f,hf⟩ := list_function h.1
  have hf' : IsCofinal (Set.range f) := by
    intro i
    obtain ⟨x,hx,z,hz,e,b⟩ := h.2 _ (listed a i)
    obtain ⟨k,rfl⟩ := (Stage.ordinal_elements _ _).mp hx
    have eq := (h.1.2 _ (listed _ k)).unique e (hf k)
    rw [eq] at b
    refine ⟨f k,⟨k,rfl⟩,?_⟩
    rcases b with e|e
    · exact (listed_inj a e).le
    · exact ((listed_lt a).mp e).le
  rw [← Ordinal.cof_toType]
  exact (Order.cof_le hf').trans (mk_range_le.trans_eq (mk_ord_toType _))

theorem power_bound {N Y F : ZFSet.{u}} {ν η : Cardinal.{u}}
    (down : ∀ {x y : ZFSet.{u}}, y ∈ N → x ∈ y → x ∈ N)
    (pow : PowerObject N (ord ν.ord) Y) (h : Injects (ord η.ord) Y F) :
    η ≤ (2 : Cardinal) ^ ν := by
  have select (i : η.ord.ToType) : ∃ z, ZFSet.pair (atOrd η.ord i) z ∈ F :=
    (h.1.2 _ (listed η.ord i)).exists
  choose Zs hz using select
  have sub (i : η.ord.ToType) : Zs i ⊆ ZFSet.mk (ordPreset ν.ord) := by
    have hY := (ZFSet.pair_mem_prod.mp (h.1.1 (hz i))).2
    have hN := down pow.1 hY
    exact fun _ hx => (pow.2 _ hN).mp hY _ (down hN hx) hx
  have inj : Function.Injective (fun i => Stage.bits ν.ord (Zs i)) := by
    intro i j e
    have eq := Stage.bits_inj ν.ord (sub i) (sub j) e
    have hi := hz i
    rw [eq] at hi
    exact listed_inj η.ord (h.2 _ _ _ hi (hz j))
  have le := mk_le_of_injective inj
  rwa [mk_set,mk_ord_toType,mk_ord_toType] at le

def HasPowerLower (N : ZFSet.{u}) (ν η : Cardinal.{u}) : Prop :=
  ∃ Y, PowerObject N (ord ν.ord) Y ∧ ∃ F ∈ N, Injects (ord η.ord) Y F

theorem no_checked_jump {ν : Cardinal.{u}} (gch : (2 : Cardinal) ^ ν = succ ν)
    (S : Stage P) (G : Set S.forcing.Conditions) :
    ¬ HasPowerLower (extension S.forcing G) ν (succ (succ ν)) := by
  rintro ⟨Y,pow,F,_,h⟩
  exact (lt_succ (succ ν)).not_ge ((power_bound
    (fun {_ _} => extension_transitive S.forcing G) pow h).trans_eq gch)
end MixedBV.Ground
end

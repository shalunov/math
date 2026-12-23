module
public import UniformArrayCoreExact
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Fintype.Lattice

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def position {a : Cardinal.{u}} (x : Slot a) : Ordinal.{u} :=
  (Ordinal.ToType.toOrd x).val

theorem position_lt {a : Cardinal.{u}} (x : Slot a) : position x < a.ord :=
  (Ordinal.ToType.toOrd x).property

def Prefix {a : Cardinal.{u}} (x : Slot a) : Set (Slot a) := {y | position y ≤ position x}

theorem prefix_card_lt {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (x : Slot a) :
    Cardinal.mk (Prefix x) < a := by
  let e (y : Prefix x) : (Order.succ (position x)).ToType :=
    Ordinal.ToType.mk ⟨position y.val,show position y.val < Order.succ (position x) from
      Order.lt_succ_iff.mpr y.property⟩
  have hE : Function.Injective e := by
    intro y z h
    apply Subtype.ext
    apply (Ordinal.ToType.mk (o:=a.ord)).symm.injective
    apply Subtype.ext
    change position y.val = position z.val
    exact congrArg (fun v : Set.Iio (Order.succ (position x)) => v.val)
      ((Ordinal.ToType.mk (o:=Order.succ (position x))).injective h)
  have hc : Cardinal.mk (Order.succ (position x)).ToType = (Order.succ (position x)).card := by simp
  exact (Cardinal.mk_le_of_injective hE).trans_lt (hc.trans_lt
    (Cardinal.lt_ord.mp ((Cardinal.isSuccLimit_ord ha).succ_lt (position_lt x))))

theorem finite_power_lt {a c : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hc : c < a) (r : ℕ) : c ^ r < a := by
  rcases ha.eq_or_lt with he|he
  · exact he ▸ Cardinal.power_lt_aleph0 (he.symm ▸ hc) Cardinal.natCast_lt_aleph0
  · by_cases h : ℵ₀ ≤ c
    · exact (Cardinal.power_nat_le h).trans_lt hc
    · exact (Cardinal.power_lt_aleph0 (lt_of_not_ge h) Cardinal.natCast_lt_aleph0).trans he

def PaletteCover (a b μ d : Cardinal.{u}) : Prop :=
  ∃ F : Slot b → SmallSubset (Slot d) μ,
    ∀ S : Set (Slot d), Cardinal.mk S < a → ∃ i, S ⊆ (F i).val

theorem paletteCover_from_cardinal_family {a b μ d : Cardinal.{u}}
    (F : Set (Set (Slot d))) (hF : Cardinal.mk F ≤ b)
    (hSmall : ∀ S ∈ F, Cardinal.mk S ≤ μ)
    (hCov : ∀ S : Set (Slot d), Cardinal.mk S < a → ∃ M ∈ F, S ⊆ M) :
    PaletteCover a b μ d := by
  let e := toOrdinalSlots hF
  let Z (i : Slot b) : SmallSubset (Slot d) μ :=
    if h : ∃ x, e x = i then ⟨h.choose.val,hSmall _ h.choose.property⟩ else ⟨∅,by simp⟩
  refine ⟨Z,fun S hS => ?_⟩
  obtain ⟨M,hM,hSM⟩ := hCov S hS
  let t : F := ⟨M,hM⟩
  refine ⟨e t,?_⟩
  have h : ∃ x, e x = e t := ⟨t,rfl⟩
  have ht : h.choose = t := e.injective h.choose_spec
  have hz : Z (e t) = (⟨h.choose.val,hSmall _ h.choose.property⟩ : SmallSubset (Slot d) μ) :=
    dite_eq_left h
  change S ⊆ (Z (e t)).val
  rw [hz]
  change S ⊆ h.choose.val
  rw [ht]
  exact hSM

theorem paletteCover_successor {a b μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (ha : a ≤ Order.succ μ)
    (hb : Order.succ μ ≤ b) : PaletteCover a b μ (Order.succ μ) := by
  let d := Order.succ μ
  have hd : d.IsRegular := Cardinal.isRegular_succ hμ
  apply paletteCover_from_cardinal_family (Set.range (fun x : Slot d => Prefix x))
    (Cardinal.mk_range_le.trans ((Cardinal.mk_ord_toType d).trans_le hb))
  · rintro S ⟨x,rfl⟩
    exact Order.le_of_lt_succ (prefix_card_lt hd.aleph0_le x)
  · intro S hS
    have hsmall : Cardinal.mk S < d.ord.cof := by rw [hd.cof_ord]; exact hS.trans_le ha
    let f : S → Ordinal.{u} := fun y => position y.val
    have hf : (⨆ y : S, f y) < d.ord := Ordinal.iSup_lt_of_lt_cof hsmall (fun y => position_lt y.val)
    let x : Slot d := Ordinal.ToType.mk ⟨⨆ y : S, f y,hf⟩
    refine ⟨Prefix x,⟨x,rfl⟩,?_⟩
    intro y hy
    change position y ≤ position x
    have hh : position x = ⨆ y : S, f y :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    rw [hh]
    exact Ordinal.le_iSup f (⟨y,hy⟩ : S)

def maxPosition {a : Cardinal.{u}} {r : ℕ} (k : Fin r) (x : Fin r → Slot a) : Fin r :=
  letI : Nonempty (Fin r) := ⟨k⟩
  (Finite.exists_max (fun i => position (x i))).choose

theorem maxPosition_spec {a : Cardinal.{u}} {r : ℕ} (k : Fin r) (x : Fin r → Slot a) (i : Fin r) :
    position (x i) ≤ position (x (maxPosition k x)) :=
  letI : Nonempty (Fin r) := ⟨k⟩
  (Finite.exists_max (fun i => position (x i))).choose_spec i

def prefixColors {a d : Cardinal.{u}} {r : ℕ} (A : Array r a (Slot d)) (x : Slot a) : Set (Slot d) :=
  Set.range (fun v : Fin r → Prefix x => A (fun i => (v i).val))

theorem prefixColors_card {a d : Cardinal.{u}} {r : ℕ} (ha : ℵ₀ ≤ a)
    (A : Array r a (Slot d)) (x : Slot a) : Cardinal.mk (prefixColors A x) < a := by
  apply Cardinal.mk_range_le.trans_lt
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
  exact finite_power_lt ha (prefix_card_lt ha x) r

theorem palette_cover_recode {r : ℕ} (hr : 2 ≤ r) {a b μ d : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hμ : ℵ₀ ≤ μ) (hmd : μ ≤ d)
    (hsc : PaletteCover a b μ d) (q : Cardinal.{u}) :
    ArrayCover r a b (Slot d) q ↔ ArrayCover r a b (Slot μ) q := by
  let k : Fin r := ⟨0,by omega⟩
  have hb := ha.trans hab
  let : Nonempty (Slot μ) := slot_nonempty hμ
  let e : Slot μ ↪ Slot d := toOrdinalSlots ((Cardinal.mk_ord_toType μ).trans_le hmd)
  refine ⟨array_palette_embedding e q,?_⟩
  obtain ⟨F,hF⟩ := hsc
  let enc (j : Slot b) : (F j).val ↪ Slot μ := toOrdinalSlots (F j).property
  let dec (j : Slot b) (y : Slot μ) : Slot d :=
    if h : ∃ z, enc j z = y then h.choose.val else zeroSlot (hμ.trans hmd)
  have hdec (j : Slot b) (z : (F j).val) : dec j (enc j z) = z.val := by
    have h : ∃ w, enc j w = enc j z := ⟨z,rfl⟩
    have hh : h.choose = z := (enc j).injective h.choose_spec
    unfold dec
    rw [dite_eq_left h,hh]
  let pick (A : Array r a (Slot d)) (x : Slot a) : Slot b :=
    (hF (prefixColors A x) (prefixColors_card ha A x)).choose
  have hPick (A : Array r a (Slot d)) (x : Slot a) :
      prefixColors A x ⊆ (F (pick A x)).val :=
    (hF (prefixColors A x) (prefixColors_card ha A x)).choose_spec
  let win (x : Fin r → Slot a) := x (maxPosition k x)
  have hmem (A : Array r a (Slot d)) (x : Fin r → Slot a) : A x ∈ (F (pick A (win x))).val := by
    apply hPick
    exact ⟨fun i => ⟨x i,maxPosition_spec k x i⟩,rfl⟩
  let ask (A : Array r a (Slot d)) : Array r a (Slot μ) :=
    fun x => enc (pick A (win x)) ⟨A x,hmem A x⟩
  let B : (Slot a × Slot b × Slot b) ↪ Slot b :=
    toOrdinalSlots (slot_card_pair hb ((Cardinal.mk_ord_toType _).trans_le hab)
      (slot_card_pair hb (Cardinal.mk_ord_toType _).le (Cardinal.mk_ord_toType _).le))
  let : Nonempty (Slot a × Slot b × Slot b) := ⟨zeroSlot ha,zeroSlot hb,zeroSlot hb⟩
  let uB := Function.invFun B
  have invB (v : Slot a × Slot b × Slot b) : uB (B v) = v := Function.leftInverse_invFun B.injective v
  let get (H : Array r b (Slot μ)) : Array r b (Slot d) := fun t =>
    let j := maxPosition k (fun i => (uB (t i)).1)
    dec (uB (t j)).2.1 (H (fun i => (uB (t i)).2.2))
  refine cofinalAt_of_coding ask get ?_ q
  rintro A H ⟨l,hl⟩
  refine ⟨fun i x => B (x,pick A x,l i x),fun x => ?_⟩
  change dec ((uB (B (x (maxPosition k _),pick A (x (maxPosition k _)),
    l (maxPosition k _) (x (maxPosition k _))))).2.1)
      (H (fun i => (uB (B (x i,pick A (x i),l i (x i)))).2.2)) = _
  simp only [invB] 
  rw [hl]
  exact hdec _ _

#print axioms paletteCover_successor
#print axioms palette_cover_recode
end
end IU.Root.Packing

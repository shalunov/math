module
public import MissingColorsExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

theorem cof_infinite {k : Cardinal.{u}} (hk : k.IsSingular) : ℵ₀ ≤ k.ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hk.aleph0_le))

theorem small_family_bounded_in_ordinal {c : Cardinal.{u}} {E : Type u}
    (h : #E < c.ord.cof) (f : E → Label c) :
    ∃ b : Label c, ∀ x, f x ≤ b := by
  let o := ⨆ x, (Ordinal.typein (α := Label c) (· < ·) (f x)) + 1
  have ho : o < c.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof h (fun x => Ordinal.typein_lt_self (f x))
  let b := Ordinal.enum (α := Label c) (· < ·)
    ⟨o, by rw [show typeLT (Label c) = c.ord from Ordinal.type_toType _]; exact ho⟩
  have hb : Ordinal.typein (α := Label c) (· < ·) b = o := Ordinal.typein_enum _ _
  refine ⟨b, fun x => (Ordinal.typein_le_typein' c.ord).mp ?_⟩
  rw [hb]
  exact (lt_add_one _).le.trans (Ordinal.le_iSup _ x)

theorem mk_Iic_label_lt {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (x : Label c) :
    #(Iic x) < c := by
  let _ := Cardinal.noMaxOrder hc
  obtain ⟨y, hy⟩ := exists_gt x
  exact (Cardinal.mk_le_mk_of_subset (fun _ hz => (show _ ≤ x from hz).trans_lt hy)).trans_lt
    ((Cardinal.mk_Iio_lt y (by rw [label_card]; exact (Ordinal.type_toType _).symm)).trans_le
      (label_card c).le)

def EventuallyDominates {c : Cardinal.{u}} (g f : Label c → Label c) : Prop :=
  ∃ b : Label c, ∀ x, b ≤ x → f x ≤ g x

def UnboundedFamily {c : Cardinal.{u}} {J : Type u} (f : J → Label c → Label c) : Prop :=
  ¬ ∃ g, ∀ j, EventuallyDominates g (f j)

def BoundingSizes (mu : Cardinal.{u}) : Set Cardinal.{u} :=
  {b | ∃ (J : Type u) (f : J → Label mu → Label mu), #J = b ∧ UnboundedFamily f}

noncomputable def boundingNumber (mu : Cardinal.{u}) : Cardinal.{u} :=
  sInf (BoundingSizes mu)

theorem full_rank_family_unbounded {mu : Cardinal.{u}} (h : ℵ₀ ≤ mu) :
    UnboundedFamily (fun f : Label mu → Label mu => f) := by
  classical
  let _ := Cardinal.noMaxOrder h
  rintro ⟨g, hg⟩
  let f (x : Label mu) : Label mu := (exists_gt (g x)).choose
  obtain ⟨b, hb⟩ := hg f
  exact (exists_gt (g b)).choose_spec.not_ge (hb b le_rfl)

theorem two_power_mem_boundingSizes {mu : Cardinal.{u}} (h : ℵ₀ ≤ mu) :
    (2 ^ mu) ∈ BoundingSizes mu := by
  refine ⟨Label mu → Label mu, id, ?_, full_rank_family_unbounded h⟩
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id, label_card, Cardinal.power_self_eq h]

theorem boundingNumber_le_two_power {mu : Cardinal.{u}} (h : ℵ₀ ≤ mu) :
    boundingNumber mu ≤ 2 ^ mu :=
  csInf_le (OrderBot.bddBelow _) (two_power_mem_boundingSizes h)

theorem exists_minimal_unbounded_family {mu : Cardinal.{u}} (h : ℵ₀ ≤ mu) :
    ∃ (J : Type u) (f : J → Label mu → Label mu),
      #J = boundingNumber mu ∧ UnboundedFamily f :=
  csInf_mem ⟨_, two_power_mem_boundingSizes h⟩

theorem boundingNumber_is_least_unbounded_set {mu : Cardinal.{u}} (h : ℵ₀ ≤ mu) :
    IsLeast {c : Cardinal.{u} | ∃ S : Set (Label mu → Label mu),
      #S = c ∧ UnboundedFamily (fun f : S => f.val)} (boundingNumber mu) := by
  classical
  have hLeast {S : Set (Label mu → Label mu)}
      (hS : UnboundedFamily (fun f : S => f.val)) : boundingNumber mu ≤ #S :=
    csInf_le (OrderBot.bddBelow _) (show #S ∈ BoundingSizes mu from ⟨S, _, rfl, hS⟩)
  obtain ⟨J, f, hJ, hf⟩ := exists_minimal_unbounded_family h
  let S := Set.range f
  have hS : UnboundedFamily (fun f : S => f.val) := by
    rintro ⟨g, hg⟩
    exact hf ⟨g, fun j => hg ⟨f j, ⟨j, rfl⟩⟩⟩
  have hc : #S = boundingNumber mu :=
    ((Cardinal.mk_range_le : #S ≤ #J).trans hJ.le).antisymm (hLeast hS)
  refine ⟨⟨S, hc, hS⟩, ?_⟩
  rintro c ⟨T, rfl, hT⟩
  exact hLeast hT

theorem eventually_dominate_small_family {mu : Cardinal.{u}} {J : Type u}
    (f : J → Label mu → Label mu) (hJ : #J < boundingNumber mu) :
    ∃ g, ∀ j, EventuallyDominates g (f j) := by
  by_contra hb
  exact hJ.not_ge (csInf_le (OrderBot.bddBelow _) (show #J ∈ BoundingSizes mu from ⟨J, f, rfl, hb⟩))

theorem finite_product_bound {I : Type u} [Finite I] {X : I → Type u} {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hX : ∀ i, #(X i) ≤ c) : #((i : I) → X i) ≤ c := by
  classical
  let e i := ((Cardinal.le_def _ _).mp ((hX i).trans (label_card c).symm.le)).some
  have hf : Function.Injective (fun x : (i : I) → X i => fun i => e i (x i)) :=
    fun _ _ h => funext (fun i => (e i).injective (congrFun h i))
  have hi : #I < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr inferInstance
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_arrow]
  simpa only [Cardinal.lift_id, label_card] using Cardinal.pow_le hc hi

theorem small_base_finite_arrows_lt {I : Type u} [Finite I] {X : Type u} {mu : Cardinal.{u}}
    (hmu : ℵ₀ ≤ mu) (hX : #X < mu) : #(I → X) < mu := by
  have hi : #I < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr inferInstance
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id]
  rcases hmu.eq_or_lt with eq | lt
  · rw [← eq] at hX ⊢
    exact Cardinal.power_lt_aleph0 hX hi
  · let c := max #X ℵ₀
    exact ((Cardinal.power_le_power_right (le_max_left _ _)).trans
      (Cardinal.pow_le (le_max_right _ _) hi)).trans_lt (max_lt hX lt)

end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.exists_minimal_unbounded_family
#print axioms InvariantsUniversality.UnequalAxes.boundingNumber_is_least_unbounded_set
#print axioms InvariantsUniversality.UnequalAxes.small_family_bounded_in_ordinal

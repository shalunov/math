import Classes

/-!
# Counting one-gauge templates at arbitrary infinite weight

Store the underlying subset, group operation tables and rational distance
cuts. This bound requires neither a bound on the continuum by κ nor
closure of κ under countable powers.
-/

namespace FixedCardinal

open Cardinal InvariantsUniversality.FamilyLeftCompletion

universe u

namespace TableCode

/-- Include each data field of the group structure. The proof fields
then agree by proof irrelevance. -/
abbrev GroupData (A : Type u) :=
  A × (A × A → A) × (A → A) × (A × A → A) × (ℕ × A → A) × (ℤ × A → A)

def operations {A : Type u} (g : Group A) : GroupData A :=
  ⟨g.one, Function.uncurry g.mul, g.inv, Function.uncurry g.div,
    Function.uncurry g.npow, Function.uncurry g.zpow⟩

theorem operations_injective {A : Type u} : Function.Injective (operations (A := A)) := by
  intro g h he
  simp only [operations, Prod.mk.injEq, Function.uncurry_injective.eq_iff] at he
  rcases g with @⟨@⟨@⟨⟨_⟩, ⟨_⟩, _, _, _, ⟨_⟩, _, _⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _, _, _⟩, _⟩
  rcases h with @⟨@⟨@⟨⟨_⟩, ⟨_⟩, _, _, _, ⟨_⟩, _, _⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _, _, _⟩, _⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
  rfl

def cuts {A : Type u} (Q : GaugeFamily A OneGaugeIndex.{u}) : Set (A × A × ℚ) :=
  {t | Q.d PUnit.unit t.1 t.2.1 < (t.2.2 : ℝ)}

theorem cuts_injective {A : Type u} : Function.Injective (cuts (A := A)) := by
  rintro ⟨d, _, _, _⟩ ⟨e, _, _, _⟩ he
  have h : d = e := by
    funext i x y
    cases i
    have hcut (q : ℚ) : d PUnit.unit x y < (q : ℝ) ↔ e PUnit.unit x y < (q : ℝ) :=
      Set.ext_iff.mp he (x, y, q)
    rcases lt_trichotomy (d PUnit.unit x y) (e PUnit.unit x y) with h | h | h
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact (hq'.not_gt ((hcut q).mp hq)).elim
    · exact h
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact (hq'.not_gt ((hcut q).mpr hq)).elim
  subst e
  rfl

abbrev Code (W : Type u) := Σ s : Set W, GroupData s × Set (s × s × ℚ)

def encode {W : Type u} (T : GaugeTemplate W OneGaugeIndex.{u}) : Code W :=
  ⟨T.carrier, operations T.group, cuts T.gauge⟩

theorem encode_injective {W : Type u} : Function.Injective (encode (W := W)) := by
  rintro ⟨s, g, Q, _, _⟩ ⟨t, h, P, _, _⟩ he
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj he
  obtain ⟨hg, hQ⟩ := Prod.mk.inj (eq_of_heq hh)
  have h₁ : g = h := operations_injective hg
  have h₂ : Q = P := cuts_injective hQ
  subst h P
  rfl

variable {κ : Cardinal.{u}}

private theorem table_le (hκ : ℵ₀ ≤ κ) {A X : Type u} (ha : #A ≤ κ) (hx : #X ≤ κ) :
    #(X → A) ≤ 2 ^ κ := by
  rw [mk_arrow, lift_id, lift_id]
  exact (power_le_power_right ha).trans
    ((power_le_power_left (aleph0_pos.trans_le hκ).ne' hx).trans_eq (power_self_eq hκ))

theorem data_le (hκ : ℵ₀ ≤ κ) {A : Type u} (ha : #A ≤ κ) :
    #(GroupData A) ≤ 2 ^ κ := by
  have h₂ : ℵ₀ ≤ 2 ^ κ := hκ.trans (cantor κ).le
  have hprod : #(A × A) ≤ κ := by
    rw [mk_prod, lift_id]
    exact mul_le_of_le hκ ha ha
  have hcount (D : Type) [Countable D] : #(D × A) ≤ κ := by
    rw [mk_prod, lift_uzero]
    exact mul_le_of_le hκ ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ) ha
  have hp {X Y : Type u} (hx : #X ≤ 2 ^ κ) (hy : #Y ≤ 2 ^ κ) : #(X × Y) ≤ 2 ^ κ := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le h₂ hx hy
  exact hp (ha.trans (cantor κ).le) (hp (table_le hκ ha hprod)
    (hp (table_le hκ ha ha) (hp (table_le hκ ha hprod)
      (hp (table_le hκ ha (hcount ℕ)) (table_le hκ ha (hcount ℤ))))))

theorem code_le (hκ : ℵ₀ ≤ κ) {W : Type u} (hw : #W = κ) : #(Code W) ≤ 2 ^ κ := by
  have h₂ : ℵ₀ ≤ 2 ^ κ := hκ.trans (cantor κ).le
  rw [Code, mk_sigma]
  refine (sum_le_sum _ (fun _ => 2 ^ κ) ?_).trans ?_
  · intro s
    have hs : #s ≤ κ := (mk_subtype_le _).trans_eq hw
    rw [mk_prod, lift_id, lift_id, mk_set]
    refine mul_le_of_le h₂ (data_le hκ hs) (power_le_power_left two_ne_zero ?_)
    rw [mk_prod, lift_id, lift_id, mk_prod, lift_uzero]
    exact mul_le_of_le hκ hs (mul_le_of_le hκ hs
      ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ))
  · rw [sum_const', mk_set, hw, Cardinal.mul_eq_self h₂]

end TableCode

/-- The set of one-gauge presentations on subsets of κ has size at most 2^κ. -/
theorem templates_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(GaugeTemplate κ.ord.ToType OneGaugeIndex.{u}) ≤ 2 ^ κ :=
  (mk_le_of_injective TableCode.encode_injective).trans
    (TableCode.code_le hκ (mk_ord_toType κ))

end FixedCardinal

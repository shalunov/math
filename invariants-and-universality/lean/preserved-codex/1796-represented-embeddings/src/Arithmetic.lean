import Mathlib.SetTheory.Cardinal.Regular

/-!
# The two cardinals in the fixed-cardinal comparison

Cofinality and singularity hold in ZFC. GCH is an explicit hypothesis
for the ground-model assertions concerning cardinal exponentiation.
-/

namespace FixedCardinal

open Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

noncomputable def fixedK : Cardinal.{u} := ℵ_ (ω₁ : Ordinal.{u})

noncomputable def fixedTheta : Cardinal.{u} := ℵ_ (ω : Ordinal.{u})

def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = Order.succ c

theorem theta_lt : fixedTheta.{u} < fixedK.{u} :=
  aleph_lt_aleph.mpr omega0_lt_omega_one

theorem theta_uncountable : ℵ₀ < fixedTheta.{u} :=
  aleph0_lt_aleph.mpr omega0_pos

theorem fixedK_uncountable : ℵ₀ < fixedK.{u} :=
  theta_uncountable.trans theta_lt

theorem fixedK_cof : fixedK.{u}.ord.cof = ℵ₁ := by
  rw [fixedK, ord_aleph, cof_omega (isSuccLimit_omega 1), cof_omega_one]

theorem theta_cof : fixedTheta.{u}.ord.cof = ℵ₀ := by
  rw [fixedTheta, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]

theorem fixedK_singular : fixedK.{u}.IsSingular := by
  refine ⟨fixedK_uncountable.le, ?_⟩
  rw [fixedK_cof]
  exact ((aleph_one_le_iff.mpr theta_uncountable).trans_lt theta_lt).ne

theorem theta_singular : fixedTheta.{u}.IsSingular := isSingular_aleph_omega0

theorem GCH.strongLimit_of_singular (h : GCH.{u}) {c : Cardinal.{u}}
    (hc : c.IsSingular) : c.IsStrongLimit := by
  refine ⟨hc.pos.ne', ?_⟩
  intro a ha
  obtain h' | h' := lt_or_ge a ℵ₀
  · exact (isStrongLimit_aleph0.isStrongPrelimit h').trans_le hc.aleph0_le
  rw [h a h']
  exact hc.isSuccLimit.succ_lt ha

theorem fixedK_strongLimit (h : GCH.{u}) : fixedK.{u}.IsStrongLimit :=
  h.strongLimit_of_singular fixedK_singular

theorem theta_strongLimit (h : GCH.{u}) : fixedTheta.{u}.IsStrongLimit :=
  h.strongLimit_of_singular theta_singular

theorem fixedK_powerlt (h : GCH.{u}) : (2 : Cardinal) ^< fixedK.{u} = fixedK.{u} := by
  apply le_antisymm
  · exact powerlt_le.mpr fun _ ha => ((fixedK_strongLimit h).isStrongPrelimit ha).le
  exact le_of_not_gt fun hc => (cantor _).not_ge (le_powerlt 2 hc)

/-- The graph of a countable sequence is a subset of size below the
cofinality, and there are just κ such subsets of a set of size κ. -/
theorem fixedK_power (h : GCH.{u}) : fixedK.{u} ^ ℵ₀ = fixedK.{u} := by
  let A := (ℵ₀ : Cardinal.{u}).out
  let B := fixedK.{u}.out
  have ha : #A = ℵ₀ := mk_out _
  have hb : #B = fixedK := mk_out _
  have hc : #(A × B) = fixedK := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, ha, hb]
    exact mul_eq_right fixedK_uncountable.le fixedK_uncountable.le aleph0_pos.ne'
  let G (f : A → B) : {s : Set (A × B) // #↥s < (#(A × B)).ord.cof} :=
    ⟨Set.range fun a => (a, f a), by
      rw [hc, fixedK_cof]
      exact mk_range_le.trans_lt (ha.trans_lt aleph0_lt_aleph_one)⟩
  have hG : Function.Injective G := by
    intro f g hfg
    funext a
    have he : Set.range (fun a => (a, f a)) = Set.range (fun a => (a, g a)) :=
      congrArg Subtype.val hfg
    have hm : (a, f a) ∈ Set.range (fun a => (a, g a)) := he ▸ ⟨a, rfl⟩
    obtain ⟨b, hbg⟩ := hm
    obtain ⟨rfl, hs⟩ := Prod.mk.inj hbg
    exact hs.symm
  have hs : IsStrongPrelimit #(A × B) := by
    rw [hc]
    exact (fixedK_strongLimit h).isStrongPrelimit
  have he := mk_le_of_injective hG
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, ha, hb, mk_subset_mk_lt_cof hs, hc] at he
  exact le_antisymm he (self_le_power _ one_lt_aleph0.le)

/-- Under GCH the n-th powerset cardinal starting at ℵ₁ is ℵ_(n+1). -/
theorem iterate_power_aleph_one (h : GCH.{u}) (n : ℕ) :
    (fun c : Cardinal.{u} => (2 : Cardinal) ^ c)^[n] ℵ₁ = ℵ_ ((n : Ordinal) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h _ (aleph0_le_aleph _), succ_aleph,
      Nat.cast_succ]

/-- The countable supremum in the missing face tables lemma. -/
theorem theta_eq_iSup_iterates (h : GCH.{u}) :
    fixedTheta.{u} = ⨆ n : ℕ, (fun c : Cardinal.{u} => (2 : Cardinal) ^ c)^[n] ℵ₁ := by
  simp_rw [iterate_power_aleph_one h]
  refine le_antisymm ?_ (ciSup_le' fun n => (aleph_lt_aleph.mpr ?_).le)
  · rw [fixedTheta, ← Ordinal.iSup_natCast,
      isNormal_aleph.map_iSup Ordinal.bddAbove_of_small]
    exact ciSup_mono Cardinal.bddAbove_of_small fun n =>
      aleph_le_aleph.mpr (le_add_of_nonneg_right zero_le_one)
  · exact isSuccLimit_omega0.add_one_lt (Ordinal.natCast_lt_omega0 n)

end FixedCardinal

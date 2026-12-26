import MBV.CapNames
import MBV.CappedUniversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

variable {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

def UniversalCapped (P : Type u) [Preorder P] (r : Cardinal.{u}) : Prop :=
  Nonempty (Levels r) ∧ ∀ l : Levels r,
    ∃ H : Name (PosetRO P), CapName l H ⊤ ∧
      ∀ c (X : Name (PosetRO P)), CapName l X c → ∃ E, EmbeddingAt (ordLabel r.ord) c X H E

theorem Mixed.universal_capped (h : Mixed A S gch d) (hκ : κ.IsSingular)
    {ρ : Cardinal.{u}} (hρ : ρ.IsSingular) : UniversalCapped (ProductOrder d) ρ := by
  refine ⟨levels_exist hρ,?_⟩
  intro l
  have hp : Nonempty (ProductOrder d) := ⟨fun i => Classical.choice (d i).nonempty⟩
  obtain ⟨H,_,hh,hu⟩ := capped_universal hp hρ (fun k _ => h.small_banks hκ k) l
  exact ⟨_,capped_name l H hh hu⟩

theorem FullPowers.gch_between (hp : FullPowers A d) {ρ : Cardinal.{u}} (hr : ρ.IsSingular) :
    ∃ t, ρ.ord.cof < t ∧ t < ρ ∧ ExactPower (ProductOrder d) t (succ t) := by
  have hω : ℵ₀ ≤ ρ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hr.aleph0_le))
  by_cases he : ∃ i, A.ν i = succ ρ.ord.cof
  · obtain ⟨i, hi⟩ := he
    refine ⟨succ (succ ρ.ord.cof), (lt_succ _).trans (lt_succ _),
      hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt hr.cof_ord_lt), ?_⟩
    apply hp.2 _ (hω.trans ((lt_succ _).trans (lt_succ _)).le)
    intro j hj
    exact A.no_consecutive i j (by rw [hi, hj])
  · exact ⟨succ ρ.ord.cof, lt_succ _, hr.isSuccLimit.succ_lt hr.cof_ord_lt,
      hp.2 _ (hω.trans (lt_succ _).le) (fun j hj => he ⟨j, hj⟩)⟩

def BadCofinal (a : GroundScale κ θ) (s : Set (Index κ)) (ρ : Cardinal.{u}) : Prop :=
  ∀ b < ρ, ∃ i ∈ s, b < succ (a.ν i) ∧ succ (a.ν i) < ρ

theorem FullGraphs.tail (hg : FullGraphs A S d) {ρ : Cardinal.{u}} (hr : ρ.IsSingular) :
    ¬BadCofinal A S ρ ↔ ∃ t < ρ, ∀ b, t < b → b < ρ → ExactHosts (ProductOrder d) b 1 := by
  constructor
  · intro hn
    unfold BadCofinal at hn
    push Not at hn
    obtain ⟨a,ha,h⟩ := hn
    have hi : ℵ₀ < ρ := hr.aleph0_le.lt_of_ne fun e => hr.not_isRegular (e ▸ isRegular_aleph0)
    refine ⟨max a ℵ₀,max_lt ha hi,?_⟩
    intro b hb hbr
    refine (hg.2 b ((le_max_right _ _).trans hb.le) ?_).1
    rintro i hs rfl
    exact hbr.not_ge (h i hs ((le_max_left _ _).trans_lt hb))
  · rintro ⟨t,ht,h⟩ bad
    obtain ⟨i,hs,hb,hbr⟩ := bad t ht
    have he := (h _ hb hbr).1.symm.trans (hg.1 i hs).1
    exact (one_lt_aleph0.trans_le
      (((A.regular i).aleph0_le.trans (le_succ _)).trans (le_succ _))).ne he

#print axioms Mixed.universal_capped
#print axioms FullPowers.gch_between
#print axioms FullGraphs.tail
end MixedBV

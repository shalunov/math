import RCSubst
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1

variable {S : Set RO}

theorem ClosedBA.sup (h : ClosedBA S) {I : Type} {f : I → RO}
    (hf : ∀ i, f i ∈ S) : (⨆ i, f i) ∈ S := by
  rw [← sSup_range]
  exact h.2 _ (by rintro _ ⟨i,rfl⟩; exact hf i)

theorem ClosedBA.inf (h : ClosedBA S) {I : Type} {f : I → RO}
    (hf : ∀ i, f i ∈ S) : (⨅ i, f i) ∈ S := by
  rw [← compl_compl (⨅ i, f i), compl_iInf]
  exact h.1 _ (h.sup (fun i => h.1 _ (hf i)))

theorem ClosedBA.bottom (h : ClosedBA S) : ⊥ ∈ S := by
  simpa using h.2 ∅ (empty_subset _)

theorem ClosedBA.top (h : ClosedBA S) : ⊤ ∈ S := by
  simpa using h.1 _ h.bottom

theorem ClosedBA.meet (h : ClosedBA S) {a b : RO} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊓ b ∈ S := by
  have e := h.2 {aᶜ,bᶜ} (insert_subset (h.1 _ ha) (singleton_subset_iff.mpr (h.1 _ hb)))
  simpa only [sSup_insert,sSup_singleton,compl_sup,compl_compl] using h.1 _ e

theorem generated_closed (z : TapeName) : ClosedBA (generated z) := by
  refine ⟨fun a ha S h hs => h.1 _ (ha S h hs),?_⟩
  intro U hu S h hs
  exact h.2 U (fun _ ha => hu ha S h hs)

theorem gen_bit (z : TapeName) (k : ℕ) : z k ∈ generated z := fun _ _ h => h k

theorem ev_gen (z : TapeName) {A : Set Cantor} (h : MeasurableSet A) :
    ev z A ∈ generated z := by
  have g := generated_closed z
  refine borel_induction (P := fun A => ev z A ∈ generated z) ?_ ?_ ?_ h
  · intro k
    rw [ev_bit]
    exact gen_bit _ _
  · intro D m hd
    rw [ev_compl z m]
    exact g.1 _ hd
  · intro D m hd
    rw [ev_iInter z m]
    exact g.inf hd

theorem gen_map (z : TapeName) {f : Cantor → Cantor} (mf : Measurable f) :
    generated (applyName f z) ⊆ generated z :=
  fun _ h => h _ (generated_closed z) (fun k => ev_gen z ((bit_meas k).preimage mf))

theorem singleton_atom (z : TapeName) (r : Cantor) {b : RO} (hb : b ∈ generated z) :
    ev z {r} ≤ b ∨ ev z {r} ≤ bᶜ := by
  let a := ev z {r}
  let D : Set RO := {q | a ≤ q ∨ a ≤ qᶜ}
  have hD : ClosedBA D := by
    constructor
    · rintro q (hq|hq)
      · exact Or.inr (by rwa [compl_compl])
      · exact Or.inl hq
    · intro U hU
      by_cases h : ∃ q ∈ U, a ≤ q
      · obtain ⟨q,hq,e⟩ := h
        exact Or.inl (e.trans (le_sSup hq))
      · right
        rw [compl_sSup]
        exact le_iInf fun q => le_iInf fun hq => (hU hq).resolve_left (fun e => h ⟨q,hq,e⟩)
  refine hb D hD fun k => ?_
  by_cases hr : r ∈ bit k
  · left
    rw [← ev_bit z k]
    exact ev_mono z (measurableSet_singleton _) (bit_meas k) (singleton_subset_iff.mpr hr)
  · right
    rw [← ev_bit z k,← ev_compl z (bit_meas k)]
    exact ev_mono z (measurableSet_singleton _) (bit_meas k).compl (singleton_subset_iff.mpr hr)

theorem atomless_iff (z : TapeName) :
    Atomless (generated z) ↔ ∀ r : Cantor, ev z {r} = ⊥ := by
  constructor
  · intro h r
    by_contra hn
    obtain ⟨b,hb,nb,lt⟩ := h _ (ev_gen z (measurableSet_singleton _)) hn
    have d := le_compl_iff_disjoint_right.mp ((singleton_atom z r hb).resolve_left lt.not_ge)
    exact nb ((disjoint_self.mp (d.mono_left lt.le)))
  intro h a ha na
  by_contra ns
  have d (k : ℕ) (hn : ¬ a ≤ z k) : a ≤ (z k)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra he
    exact ns ⟨_,(generated_closed z).meet ha (gen_bit z k),he,
      lt_of_le_of_ne inf_le_left (fun e => hn (inf_eq_left.mp e))⟩
  let r : Cantor := fun k => decide (a ≤ z k)
  let A : ℕ → Set Cantor := fun k => {t | t k = r k}
  have e : (⋂ k, A k) = {r} := by
    ext t
    rw [mem_iInter,mem_singleton_iff]
    exact ⟨fun H => funext H,fun H k => congrFun H k⟩
  have m (k : ℕ) : MeasurableSet (A k) :=
    ((measurable_pi_apply k : Measurable (fun t : Cantor => t k)).eq_const (r k)).setOf
  apply na
  apply le_bot_iff.mp
  rw [← h r,← e,ev_iInter z m]
  refine le_iInf fun k => ?_
  by_cases hk : a ≤ z k
  · rw [show A k = bit k by simp [A,bit,r,hk],ev_bit]
    exact hk
  · rw [show A k = (bit k)ᶜ by ext; simp [A,bit,r,hk],ev_compl z (bit_meas k),ev_bit]
    exact d k hk

theorem ro_ne : (⊤ : RO) ≠ ⊥ :=
  fun e => roSet_bot (P := Collapse) [] (by
    have h := roSet_top (P := Collapse) []
    rw [e] at h
    exact h)
end InvariantsUniversality.RandomCollapse10B1

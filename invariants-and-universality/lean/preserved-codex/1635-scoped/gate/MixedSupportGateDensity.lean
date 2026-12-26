import MixedSupportGateTransfer

/-! Saturation on arbitrary lower segments of Gates.OrderAt. The final
slice of any successor segment is preserved throughout. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "Q" => Prep θ ν
local notation "B" => PosetRO Q
local notation "Atom" => ExactAtom V
local notation "R" => Data θ ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

variable {A : Set (Stage θ)}

theorem exact_chain (hν : ν.IsRegular) {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (hi : #I < ν) (f : I → g.OrderAt A) (hf : Antitone f) :
    ∃ q : g.OrderAt A, (∀ i, q ≤ f i) ∧ q.val.2.entries = ⋃ i, (f i).val.2.entries := by
  obtain ⟨w,hw⟩ := lowerBound_wellOrder (g.ground_closed hν (coherent_rows_closed_short hν) A) hi f hf
  let d : Data θ ν := ⟨w.val.2.graph,⋃ i, (f i).val.2.entries,
    (card_iUnion_lt_iff_forall_of_isRegular hν hi).2 (fun i => (f i).val.2.small)⟩
  have hD (i : I) : d ≤ (f i).val.2 :=
    ⟨(hw i).2.1,fun _ h => mem_iUnion.2 ⟨i,h⟩⟩
  have hc (i : I) (t : T) : (w.val.1,cut t d) ≤ ((f i).val.1,cut t (f i).val.2) :=
    ⟨(hw i).1,cut_mono _ (hD i)⟩
  have hs : ∀ z ∈ d.entries, z.1 ∈ A := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    exact (f i).property.1 z hi
  refine ⟨⟨(w.val.1,d),hs,?_⟩,fun i => ⟨(hw i).1,hD i⟩,rfl⟩
  intro t a ha
  obtain ⟨i,hᵢ⟩ := mem_iUnion.1 ha
  refine ⟨(g.one t a).lower (hc i t) ((f i).property.2 t a hᵢ).1,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := mem_iUnion.1 hb
  exact (g.two t a b).lower (hc (max i j) t) (((f (max i j)).property.2 t a
    ((hf (le_max_left i j)).2.2 hᵢ)).2 b ((hf (le_max_right i j)).2.2 hj))

abbrev Fiber (p : g.OrderAt A) :=
  {q : g.OrderAt A // ∀ j ∈ upperBounds A, slice j q.val.2 = slice j p.val.2}

theorem fiber_chain (hν : ν.IsRegular) {p : g.OrderAt A}
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hi : #I < ν) (f : I → Fiber p) (hf : Antitone f) :
    ∃ q : Fiber p, (∀ i, q ≤ f i) ∧
      q.val.val.2.entries = ⋃ i, (f i).val.val.2.entries := by
  obtain ⟨q,hq,he⟩ := exact_chain hν hi (fun i => (f i).val) (fun _ _ e => hf e)
  refine ⟨⟨q,?_⟩,hq,he⟩
  intro j hj
  ext a
  change (j,a) ∈ q.val.2.entries ↔ _
  rw [he,mem_iUnion]
  constructor
  · rintro ⟨i,h⟩
    rw [← (f i).property j hj]
    exact h
  · intro h
    let i := Classical.choice (inferInstance : Nonempty I)
    rw [← (f i).property j hj] at h
    exact ⟨i,h⟩

theorem fiber_closed (hν : ν.IsRegular) (p : g.OrderAt A) :
    SparseSpectrum.ClosedBelow ν (Fiber p) := by
  intro o ho f hf
  cases isEmpty_or_nonempty o.ToType with
  | inl h => exact ⟨⟨p,fun _ _ => rfl⟩,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨q,hq,_⟩ := fiber_chain hν ((mk_toType _).trans_lt ho) f hf
    exact ⟨q,hq⟩

variable (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (F : Realization g) (cap : Captures F) (hA : IsLowerSet A)

include hν hGCH hCC cap hA in
theorem old_pairs {p : g.OrderAt A} (r : Fiber p) :
    ∃ q ≤ r, ∀ {t x y z w}, (t,.image x z) ∈ r.val.val.2.entries →
      (t,.image y w) ∈ r.val.val.2.entries → Ready F t x y q.val.val.1 q.val.val.2 := by
  let E := r.val.val.2.entries
  let I := E × E
  have hi : #I < ν := by
    rw [show I = (E × E) from rfl,mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le r.val.val.2.small r.val.val.2.small
  let X (i : I) := atomSourceOrTarget i.1.val.2
  let Y (i : I) := atomSourceOrTarget i.2.val.2
  let D (i : I) (q : Fiber p) :=
    Ready F i.1.val.1 (X i) (Y i) q.val.val.1 q.val.val.2
  have hd (i : I) (q : Fiber p) : ∃ s ≤ q, D i s := by
    have ht := r.val.property.1 _ i.1.property
    obtain ⟨s,hs,hW,he⟩ := one_pair F hν hGCH hCC cap hA _ ht (X i) (Y i) q.val
    refine ⟨⟨s,?_⟩,hs,hW⟩
    intro j hj
    exact (Set.ext (he j (hj ht))).trans (q.property j hj)
  obtain ⟨q,hq,hD⟩ := meet_small_dense (fiber_closed hν p) hi D hd
    (fun _ _ _ h hh => ready_mono F hh h.1 h.2) r
  exact ⟨q,hq,fun {_ _ _ _ _} e f => hD (⟨_,e⟩,⟨_,f⟩)⟩

/-- Short saturation with the original top slice fixed. Every pair
of limit entries occurs together before some subsequent refinement. -/
theorem sources_dense_top (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (F : Realization g) (cap : Captures F)
    {A : Set T} (hA : IsLowerSet A) (p : g.OrderAt A) :
    ∃ q ≤ p, SourceComplete F q.val.1 q.val.2 ∧
      (∀ z ∈ q.val.2.entries, z.2.targetVertex ∈ q.val.2.graph.vertices) ∧
      ∀ j ∈ upperBounds A, slice j q.val.2 = slice j p.val.2 := by
  classical
  choose f hf using old_pairs hν hGCH hCC F cap hA (p := p)
  let u : Fiber p := ⟨p,fun _ _ => rfl⟩
  let I := ULift.{u} ℕ
  let r (i : I) := (f^[i.down]) u
  have hr : Antitone r := by
    have ha : Antitone (fun n : ℕ => f^[n] u) := by
      apply antitone_nat_of_succ_le
      intro n
      rw [Function.iterate_succ_apply']
      exact (hf _).1
    exact fun _ _ h => ha h
  have hi : #I < ν := by
    change #(ULift.{u} ℕ) < ν
    rw [mk_uLift,mk_nat,Cardinal.lift_aleph0]
    exact hων
  obtain ⟨q,hq,he⟩ := fiber_chain hν hi r hr
  obtain ⟨s,hs,_,hs',hT⟩ := targets_dense hν q.val
  refine ⟨s,hs.trans (show q.val ≤ p from hq (ULift.up 0)),?_,hT,?_⟩
  · intro t x y z w e m
    rw [hs',he] at e m
    obtain ⟨i,hᵢ⟩ := mem_iUnion.1 e
    obtain ⟨j,hj⟩ := mem_iUnion.1 m
    let k := max i j
    have hw := (hf (r k)).2 ((hr (le_max_left i j)).2.2 hᵢ) ((hr (le_max_right i j)).2.2 hj)
    have hn : q ≤ f (r k) := by
      change q ≤ f ((f^[k.down]) u)
      have eq : f^[k.down + 1] u = f (f^[k.down] u) := Function.iterate_succ_apply' _ _ _
      rw [← eq]
      exact hq (ULift.up (k.down + 1))
    exact ready_mono F hw (hs.1.trans hn.1) (hs.2.trans hn.2)
  · intro j hj
    rw [← q.property j hj]
    unfold slice
    rw [hs']

theorem sources_dense (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (F : Realization g) (cap : Captures F)
    {A : Set T} (hA : IsLowerSet A) (p : g.OrderAt A) :
    ∃ q ≤ p, SourceComplete F q.val.1 q.val.2 ∧
      ∀ z ∈ q.val.2.entries, z.2.targetVertex ∈ q.val.2.graph.vertices := by
  obtain ⟨q,hq,hs,ht,_⟩ := sources_dense_top hν hων hGCH hCC F cap hA p
  exact ⟨q,hq,hs,ht⟩

end MixedSupport.Gate

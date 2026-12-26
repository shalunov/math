import MBV.Final

/-! §17.7.2, Prescribed local failures. The displayed cardinal values
are interpreted on the same full product, for every positive event. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical

section Ordinary
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Ordinary induced embeddings of capped graphs. Use the same family,
local guest and refinement quantifiers as in `NamedValCover`. -/
def NamedOrdCover (l : Levels ρ) (J : Type u) (d : B) : Prop :=
  ∃ Y : J → N, (∀ j, CapName l (Y j) d) ∧
    ∀ c (X : N), CapName l X c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ E, EmbeddingAt (ordLabel ρ.ord) (condition q) X (Y j) E

def namedOrdNumber (l : Levels ρ) (d : B) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ NamedOrdCover l J d}

theorem UniversalCapped.number (h : UniversalCapped P ρ) (l : Levels ρ)
    (d : B) (hd : d ≠ ⊥) : namedOrdNumber l d = 1 := by
  obtain ⟨Y,hY,hE⟩ := h.2 l
  let T := {k | ∃ J : Type u, #J = k ∧ NamedOrdCover l J d}
  have hit : 1 ∈ T := by
    refine ⟨PUnit.{u+1},mk_punit,fun _ => Y,fun _ => hY.restrict le_top,?_⟩
    intro c X hX p _ hp
    exact ⟨p,le_rfl,PUnit.unit,hE (condition p) X (hX.restrict hp)⟩
  refine (csInf_le' hit).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨J,rfl,H,_,cov⟩
  have hp : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique fun p h => (hn ⟨p,(condition_le_iff _ _).mpr h⟩).elim)
  obtain ⟨p,hp⟩ := hp
  obtain ⟨_,_,j,_⟩ := cov ⊤ Y hY p hp le_top
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨j⟩)

end Ordinary

section Finite
variable {P X : Type u} [Preorder P]

/-- Each finite family of Boolean bits can be decided below a common
refinement, without any closure hypothesis. -/
private theorem finite_power_cover [Finite X] : MixedNames.Cover P X (2 ^ #X) := by
  let E (s : Set X) (x : X) : PosetRO P := if x ∈ s then ⊤ else ⊥
  refine ⟨Set X,mk_set.le,E,fun G p => ?_⟩
  have step (s : Set X) (hs : s.Finite) :
      ∃ q ≤ p, ∀ x ∈ s, ∀ t ≤ q, condition t ≤ G x ↔ condition q ≤ G x := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨p,le_rfl,fun _ hx => hx.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      by_cases ha : ∃ r ≤ q, condition r ≤ G a
      · obtain ⟨r,hr,hr'⟩ := ha
        refine ⟨r,hr.trans hq,fun x hx t ht => ?_⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact iff_of_true ((condition_mono ht).trans hr') hr'
        exact (h x hx t (ht.trans hr)).trans (h x hx r hr).symm
      refine ⟨q,hq,fun x hx t ht => ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact iff_of_false (fun h => ha ⟨t,ht,h⟩) (fun h => ha ⟨q,le_rfl,h⟩)
      exact h x hx t ht
  obtain ⟨q,hq,h⟩ := step univ finite_univ
  let s := {x | condition q ≤ G x}
  refine ⟨q,hq,s,fun x t ht => (h x (mem_univ _) t ht).trans ?_⟩
  change x ∈ s ↔ condition t ≤ E s x
  unfold E
  by_cases he : x ∈ s
  · rw [ite_eq_left he]
    exact iff_of_true he le_top
  rw [ite_eq_right he,condition_le_iff]
  exact iff_of_false he (roSet_bot t)

theorem Preserved.finite_power (h : Preserved P) {r : Cardinal.{u}} (hr : r < ℵ₀) :
    ExactPower P r (2 ^ r) := by
  have : Finite r.ord.ToType := lt_aleph0_iff_finite.mp ((mk_ord_toType _).trans_lt hr)
  have hc := finite_power_cover (P := P) (X := r.ord.ToType)
  rw [mk_ord_toType] at hc
  exact MixedNames.powerExactTruth_eq_top hc
    (MixedNames.separated_ground _ (by rw [mk_ord_toType])) (h.1 _)

end Finite

variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}

/-- The supremum is taken only over selected successors strictly below ρ.
The empty intersection is allowed. -/
theorem sup_successors_iff (A : GroundScale κ 0) (S : Set (Index κ)) (ρ : Cardinal.{u}) :
    sSup (((fun i => succ (A.ν i)) '' S) ∩ Iio ρ) = ρ ↔ BadCofinal A S ρ := by
  let T := ((fun i => succ (A.ν i)) '' S) ∩ Iio ρ
  constructor
  · intro e b hb
    by_contra hn
    have h : sSup T ≤ b := by
      apply csSup_le'
      rintro _ ⟨⟨i,hi,rfl⟩,hlt⟩
      exact le_of_not_gt fun hgt => hn ⟨i,hi,hgt,hlt⟩
    exact hb.not_ge (e.symm.trans_le h)
  · intro h
    have hρ : ρ ∈ upperBounds T := fun _ ht => ht.2.le
    refine (csSup_le' hρ).antisymm (le_of_not_gt fun hlt => ?_)
    obtain ⟨i,hi,hgt,hlt'⟩ := h _ hlt
    exact hgt.not_ge (le_csSup ⟨ρ,hρ⟩ ⟨⟨i,hi,rfl⟩,hlt'⟩)

/-- The continuum, ordinary universality, and all singular displays of
§17.7.2. On the selected branch for r = νᵢ the value r⁺⁺ is ηᵢ.
For r = τᵢ the selected graph value r⁺ is the same ηᵢ. -/
structure PrintedDisplays (A : GroundScale κ 0) (S : Set (Index κ))
    (d : ∀ i, Factor (A.ν i)) : Prop where
  inhabited : Nonempty (ProductOrder d)
  preservation : Preserved (ProductOrder d)
  infinite : ∀ r : Cardinal.{u}, ℵ₀ ≤ r →
    ExactPower (ProductOrder d) r (if r ∈ range A.ν then succ (succ r) else succ r) ∧
    ExactHosts (ProductOrder d) r (if r ∈ (fun i => succ (A.ν i)) '' S then succ r else 1)
  singular : ∀ ρ : Cardinal.{u}, ρ.IsSingular →
    (∀ r < ρ, ∃ t < ρ, ExactPower (ProductOrder d) r t) ∧
    ExactPower (ProductOrder d) ρ (succ ρ) ∧ UniversalCapped (ProductOrder d) ρ ∧
    ∀ l : Levels ρ, ∀ c : PosetRO (ProductOrder d), c ≠ ⊥ →
      namedOrdNumber l c = 1 ∧
      Bip.number l c = namedValNumber l c ∧
      namedValNumber l c =
        (if ℵ_ ρ.ord = ρ ∨ sSup (((fun i => succ (A.ν i)) '' S) ∩ Iio ρ) = ρ
          then succ ρ else 1) ∧
      Wood.number l c = (if ℵ_ ρ.ord = ρ then succ ρ else 1)

theorem printed_displays (pc : ProductConclusions A S d) (vs : ValencySpectrum A S (ProductOrder d))
    (bs : BipSpectrum A S (ProductOrder d)) (fs : ForestSpectrum (ProductOrder d)) :
    PrintedDisplays A S d := by
  refine ⟨pc.inhabited,pc.preservation,?_,?_⟩
  · intro r hr
    constructor
    · split
      next h =>
        obtain ⟨i,rfl⟩ := h
        exact pc.powers.1 i
      next h => exact pc.powers.2 r hr (fun i he => h ⟨i,he⟩)
    · split
      next h =>
        obtain ⟨i,hi,rfl⟩ := h
        exact pc.ordinary.1 i hi
      next h => exact (pc.ordinary.2 r hr (fun i hi he => h ⟨i,hi,he⟩)).1
  intro ρ hρ
  obtain ⟨sch,small,cap,_⟩ := pc.singular ρ hρ
  refine ⟨?_,sch,cap,?_⟩
  · intro r hr
    rcases lt_or_ge r ℵ₀ with hf | hi
    · exact ⟨2 ^ r,(power_lt_aleph0 (by simp) hf).trans_le hρ.aleph0_le,
        pc.preservation.finite_power hf⟩
    exact small r hi hr
  intro l c hc
  refine ⟨cap.number l c hc,(((bs ρ hρ).2.2 l).2.2.2 c hc).1,?_,
    ((fs ρ hρ).2 l).2.2.2 c hc⟩
  simp only [sup_successors_iff]
  exact ((vs ρ hρ).2 l).2.1 c hc

#check printed_displays
#print axioms sup_successors_iff
#print axioms UniversalCapped.number
#print axioms Preserved.finite_power
#print axioms printed_displays
end MixedBV
end

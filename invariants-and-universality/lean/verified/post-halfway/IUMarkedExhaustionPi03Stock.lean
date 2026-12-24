import IUMarkedExhaustionRosterStock

namespace InvariantsUniversality.MarkedFreeze
open Set Filter Function Topology TopologicalSpace
open Submeasure
open MarkedRoster (Base Row R sameBase)
open JPCube (Cantor)
open scoped Classical
noncomputable section
namespace ExhaustionRoster

def IsPi03 {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ c : ℕ → ℕ → Set X,(∀ i j,IsClosed (c i j)) ∧ s=⋂ i,⋃ j,c i j

theorem isPi03_of_bank {X : Type*} [TopologicalSpace X] {J : Type*} [Nonempty J] [Countable J]
    (c : J→ℕ→Set X) (hc : ∀ i j, IsClosed (c i j)) :
    IsPi03 (⋂ i,⋃ j,c i j) := by
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  refine ⟨fun n=>c (g n),fun n j=>hc (g n) j,?_⟩
  ext x
  constructor
  · intro h
    exact mem_iInter.mpr fun n=>mem_iInter.mp h (g n)
  · intro h
    exact mem_iInter.mpr fun i=>by
      obtain ⟨n,rfl⟩ := hg i
      exact mem_iInter.mp h n

abbrev PosRat := {q : ℚ // 0 < q}

theorem exh_iff_finite_tails (M : ExhaustionMass) (s : Set ℕ) :
    M.Exh s ↔ ∀ q : PosRat, ∃ n : ℕ,∀ a : Finset ℕ,
      (↑a : Set ℕ) ⊆ s ∩ Ici n → M.mass (↑a : Set ℕ) ≤ (q.val : ℝ) := by
  constructor
  · intro h q
    obtain ⟨n,hn⟩ := h (q.val : ℝ) (by exact_mod_cast q.property)
    exact ⟨n,fun a ha=>(M.mono ha).trans (le_of_lt hn)⟩
  · intro h ε hε
    obtain ⟨q,hq0,hqε⟩ := exists_rat_btwn hε
    have hq' : (0:ℚ)<q := by exact_mod_cast hq0
    obtain ⟨n,hn⟩ := h ⟨q,hq'⟩
    refine ⟨n,(M.lower _ _ fun m=>?_).trans_lt hqε⟩
    let a := (Finset.range m).filter (fun i=>i∈s∩Ici n)
    have ha : (↑a : Set ℕ)=(s∩Ici n)∩Iio m := by
      ext i
      simp [a,and_comm]
    rw [←ha]
    exact hn a (ha.symm ▸ inter_subset_left)

def rowAgreement (i : ℕ) (p : K) : Set (Base×Base) :=
  {z | ∀ j,(z.1 i).val (p.perm j)=(z.2 i).val j}

theorem rowAgreement_closed (i : ℕ) (p : K) : IsClosed (rowAgreement i p) := by
  rw [show rowAgreement i p = ⋂ j : ℕ,{z : Base×Base | (z.1 i).val (p.perm j)=(z.2 i).val j} by
    ext z; simp [rowAgreement]]
  have h₁ : Continuous (fun z : Base×Base=>(z.1 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have h₂ : Continuous (fun z : Base×Base=>(z.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact isClosed_iInter fun j=>isClosed_eq ((continuous_apply _).comp h₁) ((continuous_apply _).comp h₂)

theorem closed_head_agree (j : ℕ) : IsClosed {z : Base×Base | (z.1 j).val 0=(z.2 j).val 0} := by
  have h₁ : Continuous (fun z : Base×Base=>(z.1 j).val) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  have h₂ : Continuous (fun z : Base×Base=>(z.2 j).val) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
  exact isClosed_eq ((continuous_apply 0).comp h₁) ((continuous_apply 0).comp h₂)

def headTailTest (M : ExhaustionMass) (q : PosRat) (n : ℕ) : Set (Base×Base) :=
  {z | ∀ a : Finset ℕ, (↑a : Set ℕ) ⊆ headDifferences z.1 z.2 ∩ Ici n →
    M.mass (↑a : Set ℕ) ≤ (q.val : ℝ)}

theorem headTailTest_closed (M : ExhaustionMass) (q : PosRat) (n : ℕ) :
    IsClosed (headTailTest M q n) := by
  let Bad := {a : Finset ℕ | (↑a : Set ℕ)⊆Ici n ∧ (q.val : ℝ)<M.mass (↑a : Set ℕ)}
  let Agree (a : Finset ℕ) := ⋃ j∈(↑a : Set ℕ),{z : Base×Base | (z.1 j).val 0=(z.2 j).val 0}
  have hEq : headTailTest M q n = ⋂ a : Bad,Agree a.val := by
    ext z
    constructor
    · intro h
      apply mem_iInter.mpr
      intro a
      by_contra hn
      have hsub : (↑a.val : Set ℕ) ⊆ headDifferences z.1 z.2 ∩ Ici n := by
        intro j hj
        exact ⟨fun he=>hn (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,he⟩⟩),a.property.1 hj⟩
      exact (not_lt_of_ge (h a.val hsub)) a.property.2
    · intro h a ha
      by_contra! hn
      let a' : Bad := ⟨a,ha.trans inter_subset_right,hn⟩
      have hp := mem_iInter.mp h a'
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      obtain ⟨hj,he⟩ := mem_iUnion.mp hj
      exact (ha hj).1 he
  rw [hEq]
  exact isClosed_iInter fun a=>a.val.finite_toSet.isClosed_biUnion fun j _=>closed_head_agree j

theorem idealHead_exhaustion_Pi03 (M : ExhaustionMass) (I : BorelNatIdeal)
    (hI : ∀ s : Set ℕ, I.small s ↔ M.Exh s) :
    IsPi03 {z : Base×Base | IdealHead I z.1 z.2} := by
  obtain ⟨v,hv⟩ := exists_surjective_nat K
  let c : ℕ ⊕ PosRat → ℕ → Set (Base×Base) := Sum.elim
    (fun i n=>rowAgreement i (v n)) (headTailTest M)
  have he : {z : Base×Base | IdealHead I z.1 z.2} = ⋂ i,⋃ n,c i n := by
    ext z
    change (sameBase z.1 z.2 ∧ I.small (headDifferences z.1 z.2)) ↔ _
    rw [hI,exh_iff_finite_tails]
    constructor
    · rintro ⟨h,s⟩
      apply mem_iInter.mpr
      intro i
      cases i with
      | inl i =>
        obtain ⟨p,hp,h⟩ := (MarkedRoster.row_comparison_exact _ _).mp (h i)
        obtain ⟨n,hn⟩ := hv ⟨p,hp⟩
        exact mem_iUnion.mpr ⟨n, by change z∈rowAgreement i (v n); rw [hn]; exact h⟩
      | inr q => exact mem_iUnion.mpr (s q)
    · intro h
      constructor
      · intro i
        obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp h (.inl i))
        exact (MarkedRoster.row_comparison_exact _ _).mpr ⟨(v n).perm,(v n).property,hn⟩
      · intro q
        exact mem_iUnion.mp (mem_iInter.mp h (.inr q))
  rw [he]
  exact isPi03_of_bank c (fun i n=>by cases i with
    | inl i => exact rowAgreement_closed i (v n)
    | inr q => exact headTailTest_closed M q n)

/-- Exact constructive half of paragraph (iii) for a given positive
lower-semicontinuous submeasure representing the actual ideal.
The Solecki existence theorem is not part of this interface. -/
theorem representedIdeal_exhaustion_orbit (M : ExhaustionMass) (I : BorelNatIdeal)
    (hI : ∀ s : Set ℕ, I.small s ↔ M.Exh s) :
    (∀ g x y : CLI M,dist (g*x) (g*y)=dist x y) ∧
    (∀ a b : Base, IdealHead I a b ↔ ∃ g : CLI M,g • a=b) ∧
    IsPi03 {z : Base×Base | IdealHead I z.1 z.2} :=
  ⟨Exhausted.acting_dist_mul_left M fixesZero.subtype,
    exhaustionOrbit_iff M I hI,idealHead_exhaustion_Pi03 M I hI⟩

end ExhaustionRoster
end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.idealHead_exhaustion_Pi03
#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.representedIdeal_exhaustion_orbit

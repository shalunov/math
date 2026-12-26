import IU1077SignedCells

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Presentation
noncomputable section
open Function Set Subgroup
variable {I : Type} (r : I → F₂)

abbrev Relations := R (π r)
local instance relComm : CommGroup (Relations r) where
  mul_comm a b := Subtype.ext (mem_center_iff.mp (central (π r) b.property) a.val)

def rel (i : I) : Relations r :=
  ⟨q (π r) (r i),MonoidHom.mem_ker.mpr (show π r (r i) = 1 from
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (mem_range_self _)))⟩

abbrev Tags (I : Type) := Multiplicative (I →₀ ℤ)
def read : Tags I →* Relations r :=
  AddMonoidHom.toMultiplicative (Finsupp.liftAddHom
    (fun i => zmultiplesHom _ (Additive.ofMul (rel r i))))

theorem read_single (i : I) (z : ℤ) :
    read r (Multiplicative.ofAdd (Finsupp.single i z)) = rel r i ^ z := by
  change Additive.toMul ((Finsupp.liftAddHom
    (fun i => zmultiplesHom _ (Additive.ofMul (rel r i)))) (Finsupp.single i z)) = _
  rw [Finsupp.liftAddHom_apply_single,zmultiplesHom_apply]
  rfl

theorem read_cell (c : Cell I) :
    (read r (Multiplicative.ofAdd c.count)).val = q (π r) (c.word r) := by
  have hc := mem_center_iff.mp (central (π r) (rel r c.idx).property) (q (π r) c.path)
  unfold Cell.count Cell.word
  rw [read_single,map_mul,map_mul,map_inv]
  cases h : c.pos
  · have he := mem_center_iff.mp (central (π r) ((rel r c.idx)⁻¹).property) (q (π r) c.path)
    simp only [Bool.false_eq_true,↓reduceIte,zpow_neg,zpow_one,map_inv]
    rw [show q (π r) (r c.idx) = (rel r c.idx).val from rfl,← Subgroup.coe_inv,he,mul_inv_cancel_right]
  simp only [↓reduceIte,zpow_one]
  rw [show q (π r) (r c.idx) = (rel r c.idx).val from rfl,hc,mul_inv_cancel_right]

theorem read_counts (w : Disk I) :
    (read r (Multiplicative.ofAdd (counts w))).val = q (π r) (boundary r w) := by
  induction w with
  | nil => exact (congrArg Subtype.val (map_one (read r))).trans (map_one _).symm
  | cons c w ih =>
    rw [count_cons,bd_cons,ofAdd_add,map_mul,Subgroup.coe_mul,read_cell,ih,map_mul]

theorem read_onto : Surjective (read r) := by
  intro a
  obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective (C (π r)) a.val
  have hn : w ∈ (π r).ker := by
    rw [MonoidHom.mem_ker]
    change proj (π r) (q (π r) w) = 1
    exact (congrArg (proj (π r)) hw).trans (MonoidHom.mem_ker.mp a.property)
  rw [kernel,← fill_eq] at hn
  obtain ⟨d,rfl⟩ := hn
  exact ⟨_,Subtype.ext ((read_counts r d).trans hw)⟩

omit r in
theorem realize (z : I →₀ ℤ) : ∃ w : Disk I, counts w = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨[],rfl⟩
  | add a b ha hb =>
    obtain ⟨d,rfl⟩ := ha
    obtain ⟨e,rfl⟩ := hb
    exact ⟨_,count_append d e⟩
  | single i z =>
    induction z using Int.induction_on with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨d,hd⟩ := ih
      exact ⟨d ++ [⟨i,true,1⟩],by simp [Cell.count,hd,Finsupp.single_add]⟩
    | pred n ih =>
      obtain ⟨d,hd⟩ := ih
      exact ⟨d ++ [⟨i,false,1⟩],by simp [Cell.count,hd,sub_eq_add_neg,Finsupp.single_add]⟩

/-- A signed dependence is exactly the count vector of a spherical word.
The presentation and normal closure are unchanged throughout. -/
theorem sphere_iff (z : I →₀ ℤ) :
    Multiplicative.ofAdd z ∈ (read r).ker ↔
      ∃ w : Disk I, boundary r w = 1 ∧ counts w = z := by
  constructor
  · obtain ⟨w,rfl⟩ := realize z
    intro h
    have hb : boundary r w ∈ C (π r) := by
      apply (QuotientGroup.eq_one_iff _).mp
      exact (read_counts r w).symm.trans (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
    obtain ⟨v,hv,hc⟩ := comm_balanced r hb
    exact ⟨w ++ turn v,by simp [hv],by simp [hc]⟩
  rintro ⟨w,hb,rfl⟩
  exact MonoidHom.mem_ker.mpr (Subtype.ext ((read_counts r w).trans (by rw [hb,map_one]; rfl)))

/-- Integral presentation of N/[F,N] with all spherical dependences retained. -/
def relationQuotient : (Tags I ⧸ (read r).ker) ≃* Relations r :=
  QuotientGroup.quotientKerEquivOfSurjective _ (read_onto r)

end
end IU1077.Presentation

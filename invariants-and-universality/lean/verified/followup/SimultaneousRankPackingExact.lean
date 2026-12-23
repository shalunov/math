module
public import WideRankFieldExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

abbrev Initial (a : Cardinal.{0}) := a.ord.ToType

theorem large_family_one_rank {X : Type} {δ ρ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hρ : Cardinal.IsRegular ρ) (h : Order.succ δ < ρ) {D : Set (Set X)} (f : Initial ρ → Set X)
    (hf : ∀ j, Generated δ D (f j)) :
    ∃ a < (Order.succ δ).ord, ∃ H : Set (Initial ρ), Cardinal.mk H = ρ ∧
      ∀ j ∈ H, RankedSet δ D a (f j) := by
  choose a ha using hf
  have h₁ (j : Initial ρ) : a j < (Order.succ δ).ord := (ha j).lt_succ hδ
  let enc : Set.Iio (Order.succ δ).ord ≃o Initial (Order.succ δ) := Ordinal.ToType.mk
  let m (j : Initial ρ) := enc ⟨a j,h₁ j⟩
  obtain ⟨r,hr⟩ := Cardinal.infinite_pigeonhole m (by
    rw [Initial,Cardinal.mk_ord_toType]; exact hρ.aleph0_le) (by
      rw [Initial,Initial,Cardinal.mk_ord_toType,Cardinal.mk_ord_toType,hρ.cof_ord]; exact h)
  refine ⟨(enc.symm r).val,(enc.symm r).property,m ⁻¹' {r},hr.trans (Cardinal.mk_ord_toType ρ),?_⟩
  intro j hj
  have hj' : m j = r := hj
  have eq := congrArg (fun x => (enc.symm x).val) hj'
  change (enc.symm (enc ⟨a j,h₁ j⟩)).val = _ at eq
  rw [OrderIso.symm_apply_apply] at eq
  exact eq ▸ ha j

theorem copy_slots {X I : Type} {ρ : Cardinal.{0}} (hρ : Cardinal.IsRegular ρ)
    (hI : Cardinal.mk I ≤ Cardinal.mk X) (hX : ρ ≤ Cardinal.mk X) :
    Nonempty (I × Initial ρ × X ↪ X) := by
  have hx : ℵ₀ ≤ Cardinal.mk X := hρ.aleph0_le.trans hX
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_prod,Cardinal.mk_prod,Initial,Cardinal.mk_ord_toType]
  simp only [Cardinal.lift_id]
  have h' := (mul_le_mul' hX (le_refl (Cardinal.mk X))).trans_eq (Cardinal.mul_eq_self hx)
  exact (mul_le_mul' hI h').trans_eq (Cardinal.mul_eq_self hx)

def packedFamily {X I : Type} {ρ : Cardinal.{0}} {θ : I → Cardinal.{0}}
    (e : I × Initial ρ × X ↪ X) (d : ∀ i, Initial ρ → Initial ρ → Initial (θ i))
    (A : ∀ i, Initial (θ i) → Set X) (b : Initial ρ) : Set X :=
  {x | ∃ (i : I) (j : Initial ρ) (y : X), y ∈ A i (d i j b) ∧ e (i,j,y)=x}

theorem packedFamily_section {X I : Type} {ρ : Cardinal.{0}} {θ : I → Cardinal.{0}}
    (e : I × Initial ρ × X ↪ X) (d : ∀ i, Initial ρ → Initial ρ → Initial (θ i))
    (A : ∀ i, Initial (θ i) → Set X) (i : I) (j b : Initial ρ) :
    (fun y => e (i,j,y)) ⁻¹' packedFamily e d A b = A i (d i j b) := by
  ext y
  constructor
  · rintro ⟨i',j',y',h,eq⟩
    have he := e.injective eq
    have h₁ : i' = i := congrArg Prod.fst he
    have h₂ : j' = j := congrArg (fun p : I×Initial ρ×X => p.2.1) he
    have h₃ : y' = y := congrArg (fun p : I×Initial ρ×X => p.2.2) he
    rwa [h₁,h₂,h₃] at h
  · exact fun hy => ⟨i,j,y,hy,rfl⟩

/-- Lemma 16.1.2 (uni:mbb:pack), simultaneous rank packing, with arbitrary infinite delta. -/
theorem simultaneous_rank_packing (X I : Type) (δ ρ : Cardinal.{0})
    (hδ : ℵ₀ ≤ δ) (hρ : Cardinal.IsRegular ρ) (hδρ : Order.succ δ < ρ)
    (hρX : ρ ≤ Cardinal.mk X) (hI : Cardinal.mk I ≤ Cardinal.mk X)
    (hQ : SmallPresentation δ X) (θ : I → Cardinal.{0}) (hθ : ∀ i, Cardinal.IsRegular (θ i))
    (hθρ : ∀ i, Order.succ (θ i) < ρ) (A : ∀ i, Initial (θ i) → Set X) :
    ∃ a < (Order.succ δ).ord, ∃ D : I → Set (Set X),
      (∀ i, Cardinal.mk (D i) ≤ δ) ∧
      ∀ i t, ∃ r ≤ a, RankedSet δ (D i) r (A i t) := by
  choose d hd using fun i => BBM.onto ρ (θ i) hρ (hθ i) (hθρ i)
  obtain ⟨e⟩ := copy_slots hρ hI hρX
  let E := packedFamily e d A
  have he : Cardinal.mk (Set.range E) ≤ Cardinal.mk X :=
    (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType ρ)).trans hρX
  obtain ⟨D,hD,hE⟩ := hQ (Set.range E) he
  obtain ⟨a,ha,H,hH,hR⟩ := large_family_one_rank hδ hρ hδρ E (fun b => hE _ ⟨b,rfl⟩)
  choose row hrow using fun i => hd i H hH
  let p (i : I) (x : X) := e (i,row i,x)
  let D' (i : I) := (fun U => p i ⁻¹' U) '' D
  refine ⟨a,ha,D',fun i => ?_,fun i t => ?_⟩
  · exact Cardinal.mk_image_le.trans hD
  · obtain ⟨b,hb,hbt⟩ := hrow i t
    have hr := (hR b hb).preimage (p i)
    change RankedSet δ (D' i) a ((fun y => e (i,row i,y)) ⁻¹' packedFamily e d A b) at hr
    rw [packedFamily_section,hbt] at hr
    exact ⟨a,le_rfl,hr⟩

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.simultaneous_rank_packing

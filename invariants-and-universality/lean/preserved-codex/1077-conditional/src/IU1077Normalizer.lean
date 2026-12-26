import IU1077Probe

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Subgroup Set Filter

variable {J D : Type} [Group J] [Group D]
    {X : Type} [MulAction (Witness J D) X]

abbrev NQ (F : Subgroup (J × D)) := normalizer (F : Set (J × D))
abbrev Q (F : Subgroup (J × D)) := NQ F ⧸ F.subgroupOf (NQ F)

def cls (F : Subgroup (J × D)) (w : Witness J D) : Q F :=
  if h : witnessMap J D w ∈ NQ F then
    QuotientGroup.mk' _ (⟨_,h⟩ : NQ F)
  else 1

variable {F : Subgroup (J × D)} {v w : Witness J D}

theorem cls_mul (hv : witnessMap J D v ∈ NQ F) (hw : witnessMap J D w ∈ NQ F) :
    cls F (v*w) = cls F v * cls F w := by
  have hp : witnessMap J D (v*w) ∈ NQ F :=
    (map_mul (witnessMap J D) v w).symm ▸ (NQ F).mul_mem hv hw
  unfold cls
  rw [dite_eq_left hp,dite_eq_left hv,dite_eq_left hw,← map_mul]
  exact congrArg (QuotientGroup.mk' _) (Subtype.ext (map_mul _ v w))

theorem cls_same {x : X} (hx : projected J D x = F)
    (hv : witnessMap J D v ∈ NQ F) (hw : witnessMap J D w ∈ NQ F)
    (he : v • x = w • x) : cls F v = cls F w := by
  unfold cls
  rw [dite_eq_left hv,dite_eq_left hw,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq,mem_subgroupOf]
  change (witnessMap J D v)⁻¹ * witnessMap J D w ∈ F
  rw [← hx,← map_inv, ← map_mul]
  exact mem_map.mpr ⟨v⁻¹ * w, MulAction.mem_stabilizer_iff.mpr
    (by rw [mul_smul,← he,inv_smul_smul]),rfl⟩

variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul (Witness J D) X]

theorem to_normalizer [Countable (Witness J D)] (f : (Probe D → Bool) → X)
    (hf : admissible J D f) (B : Set (Probe D → Bool)) (mb : MeasurableSet B)
    (inv : ∀ g x, x ∈ B ↔ shift g x ∈ B) (hfB : ∀ x ∈ B, projected J D (f x) = F) :
    ∃ c : Cocycle (Probe D) (Q F), ∀ g x, x ∈ B →
      ∃ w : Witness J D, w • f x = f (shift g x) ∧
        witnessMap J D w ∈ NQ F ∧ c.c g x = cls F w := by
  have sel (g : Probe D) := select_borel
    (fun x (w : Witness J D) => w • f x = f (shift g x))
    (fun w => measurableSet_eq_fun (hf.1.const_smul w) (hf.1.comp (shift_measurable g)))
    (hf.2.2 g)
  choose t mt ht using sel
  have hn (g x) (hb : x ∈ B) : witnessMap J D (t g x) ∈ NQ F :=
    normalizes _ (hfB x hb) (by rw [ht]; exact hfB _ ((inv g x).mp hb))
  let a (g : Probe D) (x : Probe D → Bool) := if x ∈ B then cls F (t g x) else 1
  refine ⟨⟨a,?_,?_⟩,fun g x hx => ⟨t g x,ht g x,hn g x hx,ite_eq_left hx⟩⟩
  · intro g k
    have he : {x | a g x = k} =
        (B ∩ ⋃ w : Witness J D, {x | t g x = w} ∩ {x | cls F w = k}) ∪
          (Bᶜ ∩ {x | (1 : Q F) = k}) := by
      ext x
      by_cases h : x ∈ B <;> simp [a,h]
    rw [he]
    exact (mb.inter (MeasurableSet.iUnion fun w =>
      (mt g w).inter (MeasurableSet.const _))).union (mb.compl.inter (MeasurableSet.const _))
  intro g h x
  by_cases hx : x ∈ B
  · have hh := (inv h x).mp hx
    simp only [a, ite_eq_left hx, ite_eq_left hh]
    rw [← cls_mul (hn g _ hh) (hn h _ hx)]
    apply cls_same (hfB x hx) (hn _ _ hx)
    · rw [map_mul]
      exact (NQ F).mul_mem (hn g _ hh) (hn h _ hx)
    rw [ht,mul_smul,ht,ht,shift_mul]
  simp [a,hx,show shift h x ∉ B from fun he => hx ((inv h x).mpr he)]

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul (Witness J D) X] in
theorem adjust_one
    {x y : X} (hx : projected J D x = F)
    {l r : Witness J D} (hv : v • x = y)
    (hl : witnessMap J D l ∈ NQ F) (hr : witnessMap J D r ∈ NQ F)
    (hn : witnessMap J D v ∈ NQ F) (he : cls F v = cls F r * (cls F l)⁻¹) :
    ∃ w ∈ (witnessMap J D).ker, w • (l⁻¹ • x) = r⁻¹ • y := by
  have hn' : witnessMap J D r⁻¹ ∈ NQ F := by
    rw [map_inv]; exact (NQ F).inv_mem hr
  have he' : cls F r⁻¹ = (cls F r)⁻¹ := by
    unfold cls
    rw [dite_eq_left hn',dite_eq_left hr,← map_inv]
    exact congrArg (QuotientGroup.mk' _) (Subtype.ext (map_inv _ r))
  have hk : witnessMap J D (l * r⁻¹) ∈ NQ F := by
    rw [map_mul]; exact (NQ F).mul_mem hl hn'
  have hq : cls F (l * r⁻¹ * v) = 1 := by
    rw [cls_mul hk hn,cls_mul hl hn',he',he,mul_assoc,inv_mul_cancel_left,mul_inv_cancel]
  have hb : witnessMap J D (l * r⁻¹ * v) ∈ NQ F := by
    rw [map_mul]; exact (NQ F).mul_mem hk hn
  unfold cls at hq
  rw [dite_eq_left hb,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,mem_subgroupOf] at hq
  change witnessMap J D (l * r⁻¹ * v) ∈ F at hq
  rw [← hx] at hq
  obtain ⟨s,hs,hseq⟩ := mem_map.mp hq
  refine ⟨r⁻¹ * v * s⁻¹ * l, MonoidHom.mem_ker.mpr ?_, ?_⟩
  · rw [map_mul,map_mul,map_inv,hseq,mul_assoc l,map_mul _ l,mul_inv_rev,
      ← mul_assoc,mul_inv_cancel,one_mul,inv_mul_cancel]
  rw [mul_smul,smul_inv_smul,mul_smul,
    inv_smul_eq_iff.mpr (MulAction.mem_stabilizer_iff.mp hs).symm,mul_smul,hv]

end
end IU1077

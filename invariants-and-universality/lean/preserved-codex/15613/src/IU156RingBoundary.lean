module
public import IU156RingLabels

/-! Theorem 15.6.1, associative rings. Match the guest generators with
admissible labels. The map is injective both on the kernel and the quotient. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section
variable {c : Cardinal.{u}} {E : Set (RingWord × RingWord)}

namespace Integral.Bounded
open SemigroupTests (Label)
variable {A : Type u} [NonUnitalRing A]

theorem matching (hc : ℵ₀ ≤ c) (hm : 0 < modulus E)
    {r : Label c → Label c → D c E} (hr : reads r)
    (hsize : Cardinal.mk A ≤ c) (hA : RingModels E A) (h3 : ∀ x y z : A, x*y*z = 0)
    (s : squareLayer A →+ D c E) (d : A →+ SmallDivisible c)
    (hd : ∀ x : squareLayer A, d x = (s x).val) :
    ∃ l : V A →+ U c E, Function.Injective l ∧
      (∀ x, residue hm (l (π A x)) = rest c E (d x)) ∧
      ∀ x y, F r (l (π A x)) (l (π A y)) = s ⟨x*y,product_mem x y⟩ := by
  have hk (v : V A) : modulus E • v = 0 := by
    rw [← natCast_zsmul,(modulus_layers hA h3).2]
  obtain ⟨I,n,hI,⟨φ⟩⟩ := bounded_torsion_cyclicDecompAt _ hm hc (V A) (V_card hsize) hk
  choose g hg using fun i => π_surjective A (φ (gen n i))
  have hg' (i : I) : (n i : ℤ) • g i ∈ squareLayer A := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π A ((n i : ℤ) • g i) = 0
    rw [map_zsmul,hg,← map_zsmul,gen_killed,map_zero]
  obtain ⟨B,hB⟩ := quotient_pairing h3 s
  obtain ⟨e,hn,hz,hF⟩ := guest_labels hr hA h3 s hI φ g hg hg' B hB
  let k := cyclicReindex (m := Letter.h) e hn
  let l := k.comp φ.symm.toAddMonoidHom
  have hl (i : I) : l (φ (gen n i)) = basis (e i) := by
    change k (φ.symm (φ _)) = _
    rw [φ.symm_apply_apply]
    exact cyclicReindex_one e hn i
  refine ⟨l,(cyclicReindex_injective _ _).comp φ.symm.injective,?_,?_⟩
  · have hker : squareLayer A ≤ ((rest c E).comp d).ker := by
      intro x hx
      apply AddMonoidHom.mem_ker.mpr
      rw [AddMonoidHom.comp_apply,show d x = (s ⟨x,hx⟩).val from hd ⟨x,hx⟩]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (s ⟨x,hx⟩).property
    let f := QuotientAddGroup.lift _ ((rest c E).comp d) hker
    have heq : ((residue hm).comp l).comp φ.toAddMonoidHom = f.comp φ.toAddMonoidHom := by
      apply cyclicSum_hom_ext n
      intro i
      change residue hm (l (φ (gen n i))) = f (φ (gen n i))
      rw [hl,residue_basis,← hg]
      change rest c E (root (e i)) = rest c E (d (g i))
      apply rest_eq (e i).hd
      rw [root_relation hm,hz,← hn,← map_zsmul]
      exact (hd ⟨_,hg' i⟩).symm
    intro x
    have ht := DFunLike.congr_fun heq (φ.symm (π A x))
    change residue hm (l (φ (φ.symm _))) = f (φ (φ.symm _)) at ht
    rw [φ.apply_symm_apply] at ht
    exact ht
  · let f := l.comp φ.toAddMonoidHom
    have heq : formPullback f f (F r) = formPullback φ.toAddMonoidHom φ.toAddMonoidHom B := by
      apply cyclicSums_form_ext n n
      intro i j
      change F r (l (φ (gen n i))) (l (φ (gen n j))) = B (φ (gen n i)) (φ (gen n j))
      rw [hl,hl,hF,hg,hg]
    intro x y
    obtain ⟨a,ha⟩ := φ.surjective (π A x)
    obtain ⟨b,hb⟩ := φ.surjective (π A y)
    have ht := DFunLike.congr_fun (DFunLike.congr_fun heq a) b
    change F r (l (φ a)) (l (φ b)) = B (φ a) (φ b) at ht
    rw [ha,hb,hB] at ht
    exact ht

theorem positive_host (hc : ℵ₀ ≤ c) (h : RingLaw.{u} E) (ha : HypothesisA c)
    (hm : 0 < modulus E) : RingHost c E := by
  obtain ⟨r,hr⟩ := tagged_table (D_card (E := E) hc) ha.2
  let := ring hm r
  refine ⟨presentation hm c,inferInstance,size hm hc,ring_models hm r,?_⟩
  intro A _ hsize hA
  obtain ⟨s,hs⟩ := embed_square hA (h A hA) hsize
  obtain ⟨d,hd⟩ := divisible_extend_subgroup (squareLayer A) ((D c E).subtype.comp s)
  obtain ⟨l,hl,hres,hmul⟩ := matching hc hm (r := r) hr hsize hA (h A hA) s d hd
  let e := ((l.comp (π A)).prod d).codRestrict (presentation hm c) hres
  refine ⟨e,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x hx
    have hz : l (π A x) = 0 := congrArg (fun y : presentation hm c => y.val.1) hx
    have hd0 : d x = 0 := congrArg (fun y : presentation hm c => y.val.2) hx
    let a : squareLayer A := ⟨x,(QuotientAddGroup.eq_zero_iff _).mp (hl (hz.trans (map_zero l).symm))⟩
    have ha : s a = 0 := Subtype.ext ((hd a).symm.trans hd0)
    exact congrArg Subtype.val (hs (ha.trans (map_zero s).symm))
  · intro x y
    apply Subtype.ext
    apply Prod.ext
    · change l (π A (x*y)) = 0
      rw [show π A (x*y) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (product_mem x y),map_zero]
    · change d (x*y) = (F r (l (π A x)) (l (π A y))).val
      rw [hmul]
      exact hd ⟨_,product_mem x y⟩

end Integral.Bounded

theorem ring_positive (hc : ℵ₀ ≤ c) (h : RingLaw.{u} E) (ha : HypothesisA c) :
    RingHost c E := by
  rcases Nat.eq_zero_or_pos (Integral.modulus E) with hm|hm
  · exact Integral.zero_host hc h ha hm
  · exact Integral.Bounded.positive_host hc h ha hm

/-- The full associative ring clause of Theorem 15.6.1. -/
theorem ring_boundary (E : Set (RingWord × RingWord)) (hc : c.IsRegular) (huc : ℵ₀ < c) :
    (RingLaw.{u} E → HypothesisA c → RingHost c E) ∧
    (¬ RingLaw.{u} E → ∀ d, HypothesisB c d → Sharp c d (RingCover c E)) := by
  refine ⟨ring_positive hc.1,?_⟩
  intro h d hb
  unfold RingLaw at h
  push Not at h
  obtain ⟨A,inst,hA,x,y,z,hne⟩ := h
  exact ring_negative_sharp hc huc hb hA x y z hne

#print axioms Integral.Bounded.matching
#print axioms Integral.Bounded.positive_host
#print axioms ring_positive
#print axioms ring_boundary
end
end IU.Root.Ch17.JointGroups.Boundary

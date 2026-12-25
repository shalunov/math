module
public import CycleRecords
public import RationalBasisTransportExact
public import SuccessiveRootsExtendHomExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal
open Function Set Coordinates SuccessiveRoots BorelTensors
noncomputable section

/-! §16.2.6, rational records. Choose the basis from the bracket images
of actual guest elements. This allows the adic homomorphism to determine
the adic part of each letter, including on mixed groups. -/

structure GuestBasis (G : Type) [AddCommGroup G] where
  idx : Type
  g : idx → G
  basis : Module.Basis idx ℚ (QEnvelope G)
  spec : ∀ i, bracket G (g i) = basis i
  card : #idx ≤ #G

theorem bracket_span (G : Type) [AddCommGroup G] :
    Submodule.span ℚ (Set.range (bracket G)) = ⊤ := by
  refine top_unique fun q _ => ?_
  induction q using LocalizedModule.induction_on with
  | _ a s =>
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (torsionPart G) a
    have hx : bracket G x ∈ Submodule.span ℚ (Set.range (bracket G)) :=
      Submodule.subset_span ⟨x,rfl⟩
    have h := (Submodule.span ℚ (Set.range (bracket G))).smul_mem
      (IsLocalization.mk' ℚ (1 : ℤ) s) hx
    have he : IsLocalization.mk' ℚ (1 : ℤ) s • bracket G x =
        LocalizedModule.mk (QuotientAddGroup.mk' (torsionPart G) x) s := by
      have h' := LocalizedModule.mk'_smul_mk ℚ (1 : ℤ)
        (QuotientAddGroup.mk' (torsionPart G) x) s 1
      rw [one_smul, mul_one] at h'
      exact h'
    rwa [he] at h

def guestBasis (G : Type) [AddCommGroup G] : GuestBasis G := by
  refine Classical.choice ?_
  obtain ⟨I,g,hg,hspan,hind⟩ := exists_linearIndependent' ℚ (bracket G)
  have hs := (hspan.trans (bracket_span G)).ge
  exact ⟨⟨I,g,Module.Basis.mk hind hs,fun i => (Module.Basis.mk_apply hind hs i).symm,
    Cardinal.mk_le_of_injective hg⟩⟩

namespace GuestBasis
variable {G C Y : Type} [AddCommGroup G] [AddCommGroup C] (B : GuestBasis G)

/-- Each guest element has a nonzero integral multiple in the span of
the chosen elements. The record multiple also clears the torsion defect. -/
theorem multiple (x : G) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ c : B.idx →₀ ℤ, m • x = assemble B.g c := by
  have hp : (B.basis.repr (bracket G x), x) ∈ records B.g := by
    rw [mem_records, wordValue]
    simp_rw [B.spec]
    exact B.basis.linearCombination_repr _
  let p : records B.g := ⟨(B.basis.repr (bracket G x), x), hp⟩
  obtain ⟨m,hm,c,hc⟩ := record_multiple B.g p
  refine ⟨m,hm,c,?_⟩
  have e := congrArg (adicProj B.g) hc
  rw [map_smul] at e
  exact e.trans (congrArg Prod.snd (integral_letter_sum B.g c))

def guestWord (l : B.idx → Y) : G →ₗ[ℤ] (Y →₀ ℚ) :=
  (rationalBasisLabels B.basis l).comp (bracket G).toIntLinearMap

theorem guestWord_g (l : B.idx → Y) (i : B.idx) :
    B.guestWord l (B.g i) = Finsupp.single (l i) 1 := by
  change rationalBasisLabels B.basis l (bracket G (B.g i)) = _
  rw [B.spec]
  simpa only [one_smul] using rationalBasisLabels_atom B.basis l i 1

variable (d : Y → C) (a : G →ₗ[ℤ] C) (l : B.idx → Y) (hl : ∀ i, d (l i) = a (B.g i))

include hl in
theorem guest_compatible (x : G) :
    (B.guestWord l x, a x) ∈ records d := by
  let P := ((wordValue d).restrictScalars ℤ).comp (B.guestWord l)
  let Q := (bracket C).toIntLinearMap.comp a
  have eq (i : B.idx) : P (B.g i) = Q (B.g i) := by
    change wordValue d (B.guestWord l (B.g i)) = bracket C (a (B.g i))
    rw [B.guestWord_g, wordValue_single, one_smul, hl]
  change P x = Q x
  obtain ⟨m,hm,c,hx⟩ := B.multiple x
  apply smul_right_injective _ (show (m : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hm)
  simp only [Int.cast_smul_eq_zsmul]
  rw [← map_zsmul, ← map_zsmul, hx]
  exact (assemble_map P.toAddMonoidHom B.g c).trans
    ((congrArg (fun v => assemble v c) (funext eq)).trans
      (assemble_map Q.toAddMonoidHom B.g c).symm)

/-- The linear extension on the rationalization paired with the original
adic map. No measurability is imposed on abstract guest homomorphisms. -/
def guestLift : G →ₗ[ℤ] records d :=
  ((B.guestWord l).prod a).codRestrict (records d).toIntSubmodule (B.guest_compatible d a l hl)

theorem guestLift_g (i : B.idx) : B.guestLift d a l hl (B.g i) = letter d (l i) :=
  Subtype.ext (Prod.ext (B.guestWord_g l i) (hl i).symm)

theorem adicProj_guestLift (x : G) : adicProj d (B.guestLift d a l hl x) = a x := rfl

end GuestBasis

#print axioms bracket_span
#print axioms guestBasis
#print axioms GuestBasis.multiple
#print axioms GuestBasis.guestWord_g
#print axioms GuestBasis.guest_compatible
#print axioms GuestBasis.guestLift
#print axioms GuestBasis.guestLift_g
#print axioms GuestBasis.adicProj_guestLift
end
end InvariantsUniversality.BorelCycles

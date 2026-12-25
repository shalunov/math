import WLowerABase

/-!
Project the two input families separately. Although the finite cuts can
depend on the input, they commute and fix one another's projected values.
Thus every diagonal entry survives and every off-diagonal entry stays zero.
This gives linear independence inside the left-translation span itself.
-/

universe u v
namespace Width.Block
open Cardinal
variable {k I : Type u} [Field k] {Q : Type v} [AddCommGroup Q] [Module k Q]
    {q : Q →ₗ[k] Q →ₗ[k] Q} {B J : Type v} {b : J → B} {g : J → Q}

theorem diagonal_independent (X : I → Q →ₗ[k] Q) (Y : I → Q)
    (diag : ∀ i, X i (Y i) ≠ 0) (off : ∀ i j, i ≠ j → X i (Y j) = 0) :
    LinearIndependent k X := by
  refine linearIndependent_iff'.mpr fun t c hc i hi => ?_
  have h := DFunLike.congr_fun hc (Y i)
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply,
      LinearMap.zero_apply] at h
  · exact (smul_eq_zero.mp h).resolve_right (diag i)
  · intro j _ hji
    rw [LinearMap.smul_apply, off j i hji, smul_zero]

theorem diagonal_support (nil : ∀ x y z, q (q x y) z = 0)
    (gen : AlgGenerates q g) (del : BlockDeletes q g b)
    (X Y : I → Q) {z : Q} (nz : z ≠ 0)
    (diag : ∀ i, q (X i) (Y i) = z) (off : ∀ i j, i ≠ j → q (X i) (Y j) = 0) :
    ∃ T : Finset B, lift.{v} #I ≤ lift.{u} #{j | b j ∈ T} := by
  obtain ⟨T, ht⟩ := support gen b z
  choose d hd dx sx using fun i => project nil gen del T (X i)
  choose e he ey _sy using fun j => project nil gen del T (Y j)
  have key (i j : I) :
      q (d i (X i)) (e j (Y j)) = d i (e j (q (X i) (Y j))) := by
    rw [(he j).prod, (hd i).prod, (hd i).comm (he j) gen, dx i _ (he j), ey j _ (hd i)]
  let L := leftSpan q g b T
  let F : I → L := fun i => ⟨q (d i (X i)), sx i⟩
  have li : LinearIndependent k F := by
    apply LinearIndependent.of_comp L.subtype
    change LinearIndependent k (fun i => q (d i (X i)))
    apply diagonal_independent _ (fun j => e j (Y j))
    · intro i
      rw [key, diag, ht _ (he i), ht _ (hd i)]
      exact nz
    · intro i j hij
      rw [key, off i j hij, map_zero, map_zero]
  refine ⟨T, li.cardinal_lift_le_rank.trans (lift_le.mpr ?_)⟩
  exact (rank_span_le _).trans mk_range_le

end Width.Block

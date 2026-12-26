import Linear
import CompactQuotient

/-!
## Small-kernel quotients with faithful finite-dimensional representations

Point separation is an explicit hypothesis. A finite subcover gives a bounded
product representation whose kernel is contained in a prescribed metric ball.
The representation descends to the corresponding compact metric quotient.
-/
namespace IU17101

namespace Representation

/-- Use the sup norm, also when the indexing family is empty. -/
noncomputable def product {G : MG} {ι : Type} [Fintype ι]
    (R : ι → Representation G) : Representation G where
  E := ∀ i, (R i).E
  map := MonoidHom.pi fun i => (R i).map
  cont := continuous_pi fun i => (R i).cont
  norm_le x := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (R i).norm_le x

theorem small_kernel (hsep : SeparatesPoints) (G : MG) [CompactSpace G]
    (ε : ℝ) (he : 0 < ε) :
    ∃ R : Representation G, ∀ z ∈ R.map.ker, dist z 1 ≤ ε := by
  let K := {x : G | ε ≤ dist x 1}
  have hc : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hne (x : K) : x.val ≠ 1 := dist_pos.mp (he.trans_le x.property)
  choose R hR using fun x : K => hsep G inferInstance x.val (hne x)
  let U (x : K) := {z : G | (R x).map z ≠ 1}
  have ho (x : K) : IsOpen (U x) := isOpen_ne_fun (R x).cont continuous_const
  have hcover : K ⊆ ⋃ x, U x := fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hR ⟨z, hz⟩⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover U ho hcover
  refine ⟨product (fun i : T => R i.val), ?_⟩
  intro z hz
  by_contra! hfar
  obtain ⟨i, hi, hdet⟩ := Set.mem_iUnion₂.mp (hT hfar.le)
  exact hdet (congrFun (MonoidHom.mem_ker.mp hz) ⟨i, hi⟩)

/-- The kernel quotient carries a faithful representation even though the
target algebra of the original representation is only a multiplicative monoid. -/
theorem linear_of_quotient {G Q : MG} [CompactSpace G] (R : Representation G)
    (e : (G ⧸ R.map.ker) ≃* Q) (he : Continuous e) : Linear Q := by
  let f := QuotientGroup.lift R.map.ker R.map le_rfl
  have hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk R.map.ker).continuous_iff.mpr R.cont
  have hfi : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, QuotientGroup.map_mk'_self]
  have hfn : ∀ y, ‖f y‖ ≤ 1 := QuotientGroup.mk_surjective.forall.mpr R.norm_le
  have hsym : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he
  refine ⟨{ E := R.E
            map := f.comp e.symm.toMonoidHom
            cont := hf.comp hsym
            norm_le := fun x => hfn (e.symm x) }, ?_⟩
  exact hfi.comp e.symm.injective

end Representation

/-- A compact linear group and a continuous contraction losing at most ε. -/
theorem linear_quotient (hsep : SeparatesPoints) (G : MG) [CompactSpace G]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (Q : MG) (_ : CompactSpace Q) (_ : Linear Q) (p : G →* Q), Continuous p ∧
      ∀ x y, dist (p x) (p y) ≤ dist x y ∧ dist x y ≤ dist (p x) (p y) + ε := by
  obtain ⟨R, hR⟩ := Representation.small_kernel hsep G ε he
  have hc : IsClosed (R.map.ker : Set G) := isClosed_eq R.cont continuous_const
  obtain ⟨Q, hQ, e, hec, hd⟩ := compact_quotient G R.map.ker hc ε hR
  exact ⟨Q, hQ, R.linear_of_quotient e hec, e.toMonoidHom.comp (QuotientGroup.mk' R.map.ker),
    hec.comp QuotientGroup.continuous_mk, hd⟩

end IU17101

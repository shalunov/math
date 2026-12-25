import BGHost

/-! A coherent family gives an internal host. Its lower quotient has actual
whole-block deletion endomorphisms. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

theorem through {X Y Z : Type u} [Group X] [Group Y] [Group Z] (f : X →* Y)
    (hf : Function.Surjective f) (g : X →* Z) (hk : f.ker ≤ g.ker) :
    ∃ t : Y →* Z, ∀ x, t (f x) = g x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let t := (QuotientGroup.lift f.ker g hk).comp e.symm.toMonoidHom
  refine ⟨t,fun x => ?_⟩
  change QuotientGroup.lift f.ker g hk (e.symm (e (QuotientGroup.mk' f.ker x))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

variable {T : Set Law} {n : ℕ} {μ : Cardinal.{u}} {Y D : Type u} [CommGroup D]
variable (Ω : Set (Profile T n μ Y D))

def Coherent : Prop :=
  ∀ (S : Finset Y), 0 < S.card → S.card ≤ n + 1 →
    ∀ x ∈ (cuts T μ Y).brunnian S, ∀ d : D,
      ∀ P ∈ Ω, (S : Set Y) ⊆ P.A → P.R x d →
      ∀ Q ∈ Ω, (S : Set Y) ⊆ Q.A → Q.R x d

abbrev Lower := Host Ω ⧸ (donor Ω).range

def lower : F T μ Y →* Lower Ω := (QuotientGroup.mk' _).comp (letters Ω)

theorem lower_onto : Function.Surjective (lower Ω) := by
  intro y
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective (donor Ω).range y
  obtain ⟨⟨x,d⟩,rfl⟩ := QuotientGroup.mk'_surjective (relations Ω) h
  refine ⟨x,?_⟩
  let π := QuotientGroup.mk' (donor Ω).range
  have hd : π (donor Ω d) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  change π (letters Ω x) = π (proj Ω (x,d))
  rw [proj_pair,map_mul,hd,mul_one]

theorem lower_ker (x : F T μ Y) : x ∈ (lower Ω).ker ↔ ∃ d, (x,d) ∈ relations Ω := by
  change QuotientGroup.mk' (donor Ω).range (letters Ω x) = 1 ↔ _
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨_,(equal_donor Ω).mp hd.symm⟩
  · rintro ⟨d,hd⟩
    exact ⟨d⁻¹,((equal_donor Ω).mpr (by rwa [inv_inv])).symm⟩

theorem lower_layer (hΩ : Coherent Ω) (hc : centralLayer (F T μ Y) (n+1) = ⊥) :
    centralLayer (Lower Ω) n = ⊥ := by
  rw [←centralLayer_map_eq_of_surjective _ (lower_onto Ω)]
  apply le_bot_iff.mp
  rw [Subgroup.map_le_iff_le_comap]
  change centralLayer (F T μ Y) n ≤ (lower Ω).ker
  refine (local_generation T μ hc _ (fun s x hx => endo_preserves_layer _ _ x hx)).trans ?_
  rw [Subgroup.closure_le]
  rintro x ⟨S,hpos,hsize,hx,hbr⟩
  apply (lower_ker Ω x).mpr
  by_cases h : Covered Ω S
  · obtain ⟨P,hP,hsub⟩ := h
    let c : P.C := ⟨_,P.last hx⟩
    have hr : P.R x (P.η c) := ⟨c,rfl,rfl⟩
    exact ⟨_,relations_pure Ω hbr (.inl ⟨P,hP,hsub⟩) (hΩ S hpos hsize x hbr _ P hP hsub hr)⟩
  · exact ⟨_,relations_pure Ω hbr (.inr rfl) (fun P hP hsub => (h ⟨P,hP,hsub⟩).elim)⟩

theorem lower_generated : Generators μ (Lower Ω) := by
  let f := lower Ω
  let g : Y × Slot μ → Lower Ω := fun j => f (markedGenerator T _ j)
  refine ⟨_,Y,g,Prod.fst,?_,?_,?_⟩
  · have e := f.map_closure (Set.range (markedGenerator T (Y × Slot μ)))
    rw [relativelyFree_genTop,←MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (lower_onto Ω),
      ←Set.range_comp] at e
    exact e.symm
  · intro i
    let A : Set Y := {j | j ≠ i}
    have hk : f.ker ≤ (f.comp (mask T μ A)).ker := by
      intro x hx
      obtain ⟨d,hd⟩ := (lower_ker Ω x).mp hx
      exact (lower_ker Ω _).mpr (relations_mask Ω hd A)
    obtain ⟨t,ht⟩ := through f (lower_onto Ω) _ hk
    refine ⟨t,fun j => ?_⟩
    unfold g
    rw [ht,MonoidHom.comp_apply,mask_gen]
    by_cases he : j.1 = i <;> simp [A,he]
  · intro i
    let k : {j : Y × Slot μ | j.1 = i} → Slot μ := fun j => j.val.2
    have hk : Function.Injective k := fun j l h =>
      Subtype.ext (Prod.ext (j.property.trans l.property.symm) h)
    exact (Cardinal.mk_le_of_injective hk).trans_eq (Cardinal.mk_ord_toType μ)

theorem host_class (hΩ : Coherent Ω) (hc : centralLayer (F T μ Y) (n+1) = ⊥)
    (hD : Models T D) : Class T n μ (Host Ω) :=
  ⟨host_models Ω hD,(donor Ω).range,donor_central Ω,lower_layer Ω hΩ hc,lower_generated Ω⟩

#print axioms lower_layer
#print axioms lower_generated
#print axioms host_class
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end


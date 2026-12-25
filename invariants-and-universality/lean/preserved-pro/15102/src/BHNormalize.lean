import BHNCodes

/-!
Each normalized representative can be found by searching the countably
many smaller tuple names obtained by reindexing the given tuple. Thus
measurability of equality on each pair of charts suffices.
-/
namespace Blocks
namespace Names
open InvariantsUniversality.LevelDivision.Code
variable {Q : Type} (c : Cover Q)

theorem chart (ht : Test c) (hin : Inter c) (rc : Recode c)
    (e : canonical c ≃ Q) (he : ∀ y, e y = read c y.val) (m j : ℕ) :
    Measurable (fun v => e.symm (c m v j)) := by
  intro S hS
  let T := Subtype.val '' S
  have mt : MeasurableSet T := (canonical_meas c ht).subtype_image hS
  have eq : (fun v => e.symm (c m v j)) ⁻¹' S =
      {v | ∃ l i, ∃ a : Fin l → Fin m, c m v j = c l (v ∘ a) i ∧ put l (v ∘ a) i ∈ T} := by
    ext v
    constructor
    · intro hv
      let x := e.symm (c m v j)
      have hx : read c x.val = c m v j := (he x).symm.trans (e.apply_symm_apply _)
      obtain ⟨l,i,w,hw,hw'⟩ := (canon_iff c).mp x.property
      have h : c l w i = c m v j := (read_put c l w i).symm.trans
        ((congrArg (read c) hw').trans hx)
      obtain ⟨a,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (least c hin rc hw h)
      exact ⟨l,i,a,h.symm,x,hv,hw'.symm⟩
    · rintro ⟨l,i,a,h,x,hx,eq⟩
      have ex : e x = c m v j :=
        (he x).trans ((congrArg (read c) eq).trans ((read_put c _ _ _).trans h.symm))
      change e.symm (c m v j) ∈ S
      rwa [← ex,e.symm_apply_apply]
  rw [eq]
  exact measurable_exists _ fun l => measurable_exists _ fun i => measurable_exists _ fun a =>
    (match_meas c ht m l j i a).inter (((put_meas l i).comp (reindex_meas a)) mt)

theorem read_pair {Z : Type} [MeasurableSpace Z] (f : Q × Q → Z)
    (hf : ∀ m l i j, Measurable
      (fun p : Tuple m × Tuple l => f (c m p.1 i, c l p.2 j))) :
    Measurable (fun p : RawName × RawName => f (read c p.1,read c p.2)) := by
  let t := fun p : RawName × RawName => (p.1.1,p.2.1)
  have mt : Measurable t := measurable_fst.fst.prodMk measurable_snd.fst
  let a := fun i : (ℕ × ℕ) × (ℕ × ℕ) => fun p : RawName × RawName =>
    f (c i.1.1 (cut i.1.1 p.1) i.1.2, c i.2.1 (cut i.2.1 p.2) i.2.2)
  refine measurable_countable_cases t mt a fun i => ?_
  exact (hf i.1.1 i.2.1 i.1.2 i.2.2).comp
    (((cut_meas _).comp measurable_fst).prodMk ((cut_meas _).comp measurable_snd))

end Names

open InvariantsUniversality.LevelDivision

theorem quotient_borel {Q : Type} (cover : ∀ m : ℕ, (Fin m → ℝ) → ℕ → Q)
    (onto : ∀ x, ∃ m v j, cover m v j = x)
    (eq : ∀ m l i j, MeasurableSet {p : (Fin m → ℝ) × (Fin l → ℝ) |
      cover m p.1 i = cover l p.2 j})
    (inter : ∀ x m v j l w h, cover m v j = x → cover l w h = x →
      ∃ r u a, cover r u a = x ∧ Set.range u ⊆ Set.range v ∩ Set.range w)
    (recode : ∀ m v j l w, Set.range v ⊆ Set.range w → ∃ i, cover m v j = cover l w i) :
    ∃ _ : MeasurableSpace Q, StandardBorelSpace Q ∧
      (∀ m j, Measurable (fun v => cover m v j)) ∧
      (∀ {Z : Type} [MeasurableSpace Z] (f : Q × Q → Z),
        (∀ m l i j, Measurable (fun p : (Fin m → ℝ) × (Fin l → ℝ) =>
          f (cover m p.1 i,cover l p.2 j))) → Measurable f) := by
  let N := Names.canonical cover
  let : StandardBorelSpace N := (Names.canonical_meas cover eq).standardBorel
  let e : N ≃ Q := Equiv.ofBijective _ (Names.read_bijective cover onto inter recode)
  let : MeasurableSpace Q := MeasurableSpace.comap e.symm inferInstance
  refine ⟨inferInstance,measuredModelOfEquiv e.symm,?_,?_⟩
  · intro m j
    exact measurable_comap_iff.mpr (Names.chart cover eq inter recode e (fun _ => rfl) m j)
  · intro Z _ f hf
    let g := fun x => (e.symm x).val
    have mg : Measurable g := (comap_measurable e.symm).subtype_coe
    have h : Measurable (fun p : Q × Q => f (e (e.symm p.1),e (e.symm p.2))) :=
      (Names.read_pair cover f hf).comp ((mg.comp measurable_fst).prodMk (mg.comp measurable_snd))
    simpa only [e.apply_symm_apply,Prod.mk.eta] using h

end Blocks

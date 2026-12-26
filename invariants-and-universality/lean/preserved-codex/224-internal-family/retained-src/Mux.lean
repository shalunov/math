import PrefixPrinted

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Equiv
open InvariantsUniversality.LeastSupports.GoodPrefix
namespace RMatching.Converse
noncomputable section

instance fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance
abbrev noise (I : Type*) := infinitePi (fun _ : I => fair)

variable {I J : Type*} {U : Set I} {K : Set J}

structure Coding (δ : U → K) where
  size : K → ℕ
  pos : ∀ j, 0 < size j
  order : ∀ j, Fin (size j) ≃ {i : U // δ i = j}

def coding (δ : U → K) (sur : Function.Surjective δ)
    (fin : ∀ j : K, {i : U | δ i = j}.Finite) : Coding δ := by
  letI : ∀ j, Fintype {i : U // δ i = j} := fun j => (fin j).fintype
  refine ⟨fun j => Fintype.card {i : U // δ i = j}, ?_, fun j => (Fintype.equivFin _).symm⟩
  intro j
  obtain ⟨i, hi⟩ := sur j
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

def pack {n : ℕ} (hn : 0 < n) (x : Fin n → Tape) : Tape :=
  fun t => x ⟨t % n, Nat.mod_lt _ hn⟩ (t / n)

def mux {δ : U → K} (c : Coding δ) (r : I → Tape) (j : K) : Tape :=
  pack (c.pos j) (fun k => r (c.order j k).val.val)

theorem mux_preserving {δ : U → K} (c : Coding δ) :
    MeasurePreserving (mux c) (noise I) (noise K) := by
  let e : K × ℕ ≃ U × ℕ :=
    (sigmaEquivProd K ℕ).symm.trans <| (sigmaCongrRight fun j : K =>
      letI : NeZero (c.size j) := ⟨(c.pos j).ne'⟩
      (Nat.divModEquiv (c.size j)).trans <|
        (prodComm _ _).trans (prodCongr (c.order j) (Equiv.refl ℕ))).trans <|
      (sigmaProdDistrib _ ℕ).symm.trans (prodCongr (sigmaFiberEquiv δ) (Equiv.refl ℕ))
  let u := uniformOn (Set.univ : Set Bool)
  have : IsProbabilityMeasure u := by unfold u; infer_instance
  have h : MeasurePreserving (fun x : U × ℕ → Bool => x ∘ e)
      (infinitePi fun _ : U × ℕ => u) (infinitePi fun _ : K × ℕ => u) := by
    have he : (fun x : U × ℕ → Bool => x ∘ e) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm) := by
      funext x p
      obtain ⟨q, rfl⟩ := e.symm.surjective p
      rw [MeasurableEquiv.coe_piCongrLeft, piCongrLeft_apply_apply, Function.comp_apply,
        e.apply_symm_apply]
    rw [he]
    exact ⟨MeasurableEquiv.measurable _, infinitePi_map_piCongrLeft (fun _ : K × ℕ => u) e.symm⟩
  have hr : MeasurePreserving U.domRestrict (noise I) (noise U) :=
    ⟨by fun_prop, infinitePi_map_restrict' (fun _ : I => fair)⟩
  have hf : MeasurePreserving (MeasurableEquiv.curry U ℕ Bool).symm (noise U)
      (infinitePi fun _ : U × ℕ => u) :=
    ⟨MeasurableEquiv.measurable _, infinitePi_map_curry_symm (fun _ _ => u)⟩
  have hg : MeasurePreserving (MeasurableEquiv.curry K ℕ Bool)
      (infinitePi fun _ : K × ℕ => u) (noise K) :=
    ⟨MeasurableEquiv.measurable _, infinitePi_map_curry (fun _ _ => u)⟩
  exact hg.comp (h.comp (hf.comp hr))

end
end RMatching.Converse

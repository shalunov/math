import IUGHSigma
import IUChoiceTrees

/-! A single complete real index. Parameters for a universal closed set
record which members of a countable basis constitute its complement. -/
open Set MeasureTheory GH
namespace IUA11
set_option synthInstance.maxSize 4096
namespace Choice

theorem par_large : Uncountable Par := by
  refine ⟨fun h => ?_⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Par
  obtain ⟨n,hn⟩ := hf (fun i => f i i + 1)
  exact Nat.ne_of_lt (Nat.lt_succ_self (f n n)) (congrFun hn n)

noncomputable def split : Par ≃ₜ Par × Par :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℕ) Equiv.natSumNatEquivNat).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow

theorem universal_closed (Z : Type) [TopologicalSpace Z] [PolishSpace Z] :
    ∃ F : Set (Par × Z), IsClosed F ∧
      ∀ H : Set Z, IsClosed H → ∃ q : Par, ∀ z, (q,z) ∈ F ↔ z ∈ H := by
  classical
  obtain ⟨b,hb,_,basis⟩ := TopologicalSpace.exists_countable_basis Z
  let := hb.toEncodable
  let F := {p : Par × Z | ∀ i : b, p.1 (Encodable.encode i) = 0 ∨ p.2 ∉ i.val}
  refine ⟨F,?_,?_⟩
  · unfold F
    rw [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [ofPred_or,← compl_ofPred]
    exact (isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const).union
      (((basis.isOpen i.property).preimage continuous_snd).isClosed_compl)
  · intro H hH
    let e (i : b) : ℕ := if i.val ⊆ Hᶜ then 1 else 0
    let q := Function.extend (Encodable.encode (α := b)) e (fun _ => 0)
    have hq (i : b) : q (Encodable.encode i) = e i :=
      Encodable.encode_injective.extend_apply e _ _
    refine ⟨q,fun z => ?_⟩
    change (∀ i : b, q (Encodable.encode i) = 0 ∨ z ∉ i.val) ↔ z ∈ H
    constructor
    · intro h
      by_contra hn
      obtain ⟨U,hU,hz,hs⟩ := basis.isOpen_iff.mp hH.isOpen_compl z hn
      have he := (h ⟨U,hU⟩).resolve_right (not_not.mpr hz)
      rw [hq] at he
      simp [e,hs] at he
    · intro h i
      rw [hq]
      by_cases hs : i.val ⊆ Hᶜ
      · exact Or.inr fun hi => hs hi h
      · exact Or.inl (ite_eq_right hs)

theorem analytic_image {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : Set X} (hs : AnalyticSet s)
    {f : X → Y} (hf : Measurable f) : AnalyticSet (f '' s) := by
  obtain ⟨F,hF,h⟩ := closed_projection hs
  have he := hF.measurableSet.analyticSet_image (hf.comp measurable_fst)
  convert he using 1
  ext y
  simp [h]

end Choice

def CompleteIndex (U : Set Par) : Prop :=
  Sigma12 U ∧ ∀ (T : Type) [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] (A : Set T), Sigma12 A →
      ∃ f : T → Par, Measurable f ∧ ∀ t, t ∈ A ↔ f t ∈ U

theorem exists_completeIndex : ∃ U, CompleteIndex U := by
  obtain ⟨F,hF,hu⟩ := Choice.universal_closed ((Par × Par) × Par)
  let e := Choice.split
  let B : Set (Par × Par) := {p | ¬ ∃ w, ((e p.1).1, ((e p.1).2,p.2), w) ∈ F}
  let U := {x | ∃ y, (x,y) ∈ B}
  refine ⟨U,⟨B,?_,fun _ => Iff.rfl⟩,?_⟩
  · let g (p : (Par × Par) × Par) := ((e p.1.1).1, ((e p.1.1).2,p.1.2), p.2)
    have hc : Continuous g := by unfold g; fun_prop
    have he := (hF.preimage hc).analyticSet.image_of_continuous continuous_fst
    convert he using 1
    ext p
    simp [B,g]
  intro T _ _ _ _ A hA
  cases isEmpty_or_nonempty T with
  | inl h => exact ⟨fun _ => 0,measurable_const,fun t => isEmptyElim t⟩
  | inr h =>
    have := Choice.par_large
    have : Uncountable (T × Par) := Function.Injective.uncountable
      (f := Prod.mk (Classical.arbitrary T)) (fun _ _ ht => congrArg Prod.snd ht)
    let i : T × Par ≃ᵐ Par :=
      PolishSpace.measurableEquivOfNotCountable not_countable not_countable
    let j (t : T) := i (t,0)
    have mj : Measurable j := i.measurable.comp (measurable_id.prodMk measurable_const)
    let f (p : T × Par) := (j p.1,p.2)
    have mf : Measurable f := (mj.comp measurable_fst).prodMk measurable_snd
    have inj : Function.Injective f := by
      intro p q he
      have h₁ : i (p.1,0) = i (q.1,0) := congrArg Prod.fst he
      have h₂ : (f p).2 = (f q).2 := congrArg Prod.snd he
      have h₃ := congrArg Prod.fst (i.injective h₁)
      exact Prod.ext h₃ h₂
    obtain ⟨S,hs,h⟩ := hA
    obtain ⟨H,hH,hp⟩ := Choice.closed_projection (Choice.analytic_image hs mf)
    obtain ⟨q,hq⟩ := hu H hH
    refine ⟨fun t => e.symm (q,j t),
      e.symm.continuous.measurable.comp (measurable_const.prodMk mj),fun t => ?_⟩
    rw [h]
    apply exists_congr
    intro y
    change ((t,y) ∈ S) ↔ ¬ ∃ w, ((e (e.symm (q,j t))).1,
      ((e (e.symm (q,j t))).2,y), w) ∈ F
    simp only [e.apply_symm_apply,hq,← hp]
    change _ ↔ ¬ f (t,y) ∈ f '' Sᶜ
    rw [inj.mem_set_image,mem_compl_iff,not_not]

end IUA11

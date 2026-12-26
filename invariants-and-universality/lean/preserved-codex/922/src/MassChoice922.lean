import CategoryChoice922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open IU923.Law (Frac truth matrix matrix_ar matrix_mono val projection_iff tagged)
open scoped ENNReal

theorem A.image {α : Type} [Primcodable α] {f : RealVar → X}
    {P : RealVar → α → Prop} (hf : Fn f) (hp : Ar P) :
    A (fun x i => ∃ r, f r = x ∧ P r i) := by
  have h : Ar (fun r (_ : α) => f (slice r 0) = data r) := by
    simp only [funext_iff]
    have u : Fn (fun r => f (slice r 0)) := (ar_slice hf.graph).sub
      ((const 0).pair Computable.id)
    exact Ar.all ((u.eq (tape_fn 0)).sub snd)
  refine ⟨_,h.conj ((ar_slice hp).sub ((const 0).pair Computable.id)),fun x i => ?_⟩
  constructor
  · rintro ⟨v,d,w⟩
    obtain ⟨r,hr,hs⟩ := supplyAll x (fun _ => v)
    exact ⟨r,hr,by rw [hs,hr]; exact ⟨d,w⟩⟩
  rintro ⟨r,rfl,d,w⟩
  exact ⟨_,d,w⟩

theorem Simple.proj {p : X → Prop} (h : Simple p) : IU923.proj id p := by
  obtain ⟨P,hp,e⟩ := h
  exact (IU923.proj_of_ar (p := fun r => P r 0) (hp.sub (const 0)) (tape_fn 0)).congr
    (fun x => (exists_congr fun _ => and_comm).trans (e x 0).symm)

def lifted (O : RealVar → K → Prop) (r : RealVar) (k : K) :=
  pref (input r) k.1.length = k.1.map left ∧ O (slice r 0) (k.1.map right,k.2)

theorem lifted_ar {O : RealVar → K → Prop} (h : Ar O) : Ar (lifted O) := by
  have m {f : ℕ → ℕ} (hf : Primrec f) : Computable (fun k : K => k.1.map f) :=
    (Primrec.list_map Primrec.fst (Primrec₂.mk (hf.comp Primrec.snd))).to_comp
  exact (((Numerical.fn_word (f := fun r (_ : K) => input r) (input_fn.sub snd)
    (list_length.comp fst))).eq (.lift (m pl))).conj
    ((ar_slice h).sub ((const 0).pair ((m pr).pair snd)))

theorem section_cuts {μ : Measure X} (hμ : eff μ) {P : X → X → Prop} (h : delta P) :
    A (fun x (d : Frac) => IU923.Law.val d < μ {y | P x y}) := by
  have m : Simple (fun z => P (left ∘ z) (right ∘ z)) := an_simple (read_pair h.1)
  have l : IU923.proj (IU923.natTag id) (fun a : X × ℕ => P (left ∘ a.1) (right ∘ a.1)) :=
    (m.proj.comp Prod.fst).recode .fst (by intros; simp [IU923.natTag,IU923.pairB])
  obtain ⟨t,ht⟩ := l
  obtain ⟨O,ho,hs,hc⟩ := IU923.oracle_of_proj (P := IU923.Law.truth μ) (law_of_eff hμ).2.1
  obtain ⟨s,_,he⟩ := hc id
  have hm := (matrix_ar t (lifted_ar ho)).sub ((const 0).pair (Computable.id (α := Frac)))
  refine (A.image input_fn hm).iff fun x d => ?_
  have mp : MeasurableSet {z : X | P (left ∘ z) (right ∘ z)} :=
    measurable_field (P := fun z _ => P (left ∘ z) (right ∘ z))
      ⟨read_pair h.1,read_pair h.2⟩ |>.preimage (measurable_id.prodMk (measurable_const (a := id)))
  have mass : (μ.map (zip x)) {z | ∃ w, IU923.accepts t (tagged 0) z w} = μ {y | P x y} := by
    have f : {z | ∃ w, IU923.accepts t (tagged 0) z w} =
        {z : X | P (left ∘ z) (right ∘ z)} := Set.ext fun z => (ht (z,0)).symm
    rw [f,Measure.map_apply (zip_cont _).measurable mp]
    simp only [Set.preimage_ofPred_eq,Function.comp_def,zip,left,right,unpair_pair]
  have : IsProbabilityMeasure (μ.map (zip x)) :=
    (Measure.isProbabilityMeasure_map_iff (zip_cont _).measurable.aemeasurable).mpr hμ.1
  rw [← mass]
  refine Iff.trans ?_ (projection_iff (μ.map (zip x)) t (0,d)).symm
  constructor
  · rintro ⟨r,rfl,f⟩
    refine ⟨_,matrix_mono f ?_⟩
    intro k hk
    rw [zip_truth]
    exact ⟨hk.1,by simpa only [IU923.Law.truth,IU923.Law.val,IU922.cyl_eq,Brief922.cut] using hs _ _ hk.2⟩
  rintro ⟨b,w⟩
  obtain ⟨r,f,g,j⟩ := combine b x s
  refine ⟨r,g,?_⟩
  rw [f]
  refine matrix_mono w ?_
  intro k hk
  rw [zip_truth] at hk
  unfold lifted
  rw [g,j]
  exact ⟨hk.1,he _ (by simpa only [IU923.Law.truth,IU923.Law.val,IU922.cyl_eq,Brief922.cut] using hk.2)⟩

theorem measure_quantifier {μ : Measure X} (hμ : eff μ) : Quantifier (fun U => 0 < μ U) := by
  have := hμ.1
  intro P h
  constructor
  · exact ((section_cuts hμ h).sub (const (0,0))).iff fun _ _ => by simp [IU923.Law.val]
  have a := section_cuts hμ (d_not h)
  refine (A.all (s := fun x (_ : ℕ) n => IU923.Law.val (n,n) < μ {y | ¬P x y})
    (a.sub (snd.pair snd))).iff fun x _ => ?_
  have m : MeasurableSet {y | P x y} :=
    (measurable_field h).preimage (measurable_const.prodMk measurable_id)
  exact IU923.complement_cuts m

end
end RealTests
end IU922

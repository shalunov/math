import BGuard

namespace Blocks.System
open scoped Classical
variable {k I : Type} [Field k] {lie : Bool} {T : Set (Term k × Term k)} {n m : ℕ}
    {P : I → Sheet k (ℕ → k) ℝ ℕ} (A : System P lie T n)
    {Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)}

theorem criterion (hΦ : A.Agrees Φ) (x : A.Words m) (v : Params m) :
    A.atV v x ∈ A.K ↔
      ∀ l : ℕ, ∀ t : Fin l → Fin m, (∃ i, Set.range (v ∘ t) ⊆ (P i).region) →
        (Φ (retain A.gen A.del (Set.range (v ∘ t)) (A.atV v x))).2 = 0 := by
  constructor
  · rintro hx l t ⟨i,hi⟩
    have e := hΦ i (retain A.gen A.del (Set.range (v ∘ t)) (A.atV v x))
    rw [retain_inter, Set.inter_eq_self_of_subset_right hi] at e
    exact (congrArg Prod.snd e).trans (hx i _)
  · intro h i s
    let u := (P i).region ∩ s
    obtain ⟨l,w,hw⟩ := params_of_finite _ ((Set.finite_range v).inter_of_left u)
    choose t ht using fun j => (show w j ∈ Set.range v ∩ u by rw [← hw]; exact Set.mem_range_self _).1
    have e : Set.range (v ∘ t) = Set.range v ∩ u := (congrArg Set.range (funext ht)).trans hw
    have hz := h l t ⟨i,e.le.trans (Set.inter_subset_right.trans Set.inter_subset_left)⟩
    rw [e,A.cut_eq _ u v (fun j => and_iff_right (Set.mem_range_self j))] at hz
    have h' := hΦ i (retain A.gen A.del s (A.atV v x))
    rw [retain_inter] at h'
    exact (congrArg Prod.snd h').symm.trans hz

variable [MeasurableSpace k] [MeasurableSingletonClass k] [Countable k]

theorem cut_measurable (he : Exact lie T n) (hv : A.Visible Φ)
    (s : Params m → Set ℝ) (hs : ∀ j, MeasurableSet {v | v j ∈ s v}) (x : A.Words m) :
    Measurable (fun v => Φ (retain A.gen A.del (s v) (A.atV v x))) := by
  have hm := A.wmodel m
  have hx : x ∈ Submodule.span k (wordSet (A.vmul m) (A.varW m) n) := by
    rw [wordSet_span hm.1 (he.1 _ _ hm) (A.wgen m)]
    trivial
  refine Submodule.span_induction (p := fun z _ =>
    Measurable (fun v => Φ (retain A.gen A.del (s v) (A.atV v z)))) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨r,hr,w,rfl⟩
    have mh := (hv r hr (fun j => (w j).2)).comp
      (Measurable.of_eval (f := fun v : Params m => fun j => v (w j).1)
        (fun j => measurable_pi_apply _))
    have eq (v : Params m) :
        Φ (retain A.gen A.del (s v) (A.atV v (word (A.vmul m) r (A.varW m ∘ w)))) =
        if ∀ j, v (w j).1 ∈ s v then
          Φ (word A.E.op r (A.g ∘ fun j => (v (w j).1,(w j).2))) else 0 := by
      rw [A.atV_word,retain_word]
      simp only [Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.range_subset_iff,
        Function.comp_apply,apply_ite Φ,map_zero]
    simp only [eq]
    exact Measurable.ite (by rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j => hs _) mh
      measurable_const
  · intro a b _ _ ha hb
    simp only [map_add]
    exact ((d_add k).comp (ha.fst.prodMk hb.fst)).prodMk
      ((d_add k).comp (ha.snd.prodMk hb.snd))
  · intro r a _ ha
    simp only [map_smul]
    exact ((d_smul k r).comp ha.fst).prodMk ((d_smul k r).comp ha.snd)

end Blocks.System

import PowerGraphs1796
import Assembly1795

/-! Realize the ordinary selectors on one standard index type. Different
indices cannot receive each other in both directions. The omission input
is consumed from the nominal ordinary §17.9.5 theorem. -/
noncomputable section
namespace IU1796.Selector
open Cardinal Topology IU1631 FixedCardinal
universe u

def Reduced {A : Type (u+1)} (P : A → Prop) (R : A → A → Prop) (κ : Cardinal.{u}) :=
  (∃ H : Color (2 ^ κ) → A, (∀ i, P (H i)) ∧
    (∀ i j, R (H i) (H j) → R (H j) (H i) → i = j) ∧
    ∃ choose : Subtype P → Color (2 ^ κ), ∀ x, R (H (choose x)) x.val) ∧
  ∀ (I : Type u), #I < 2 ^ κ → ∀ L : I → A, (∀ i, P (L i)) →
    ∃ X, P X ∧ ∀ i, ¬R (L i) X

theorem reduce {A : Type (u+1)} {P : A → Prop} {R : A → A → Prop} {κ : Cardinal.{u}}
    (r : ∀ x, R x x) (t : ∀ {x y z}, R x y → R y z → R x z)
    (h : Exact P R (2 ^ κ)) : Reduced P R κ := by
  obtain ⟨⟨I,H,card,ok,covers⟩,small⟩ := h
  let s : Setoid I :=
    ⟨fun i j => R (H i) (H j) ∧ R (H j) (H i),
      fun _ => ⟨r _,r _⟩,fun a => a.symm,fun a b => ⟨t a.1 b.1,t b.2 a.2⟩⟩
  let L : Quotient s → A := fun i => H i.out
  have cov (x : Subtype P) : ∃ i, R (L i) x.val := by
    obtain ⟨i,e⟩ := covers _ x.property
    have d : s.r (Quotient.mk s i).out i := Quotient.exact (Quotient.out_eq _)
    exact ⟨Quotient.mk s i,t d.1 e⟩
  choose sel p using cov
  have size : #(Quotient s) = 2 ^ κ :=
    (mk_quotient_le.trans_eq card).antisymm
      (small _ L ⟨fun _ => ok _,fun x hx => ⟨_,p ⟨x,hx⟩⟩⟩)
  obtain ⟨e⟩ : Nonempty (Color (2 ^ κ) ≃ Quotient s) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans size.symm)
  refine ⟨⟨L ∘ e,fun _ => ok _,?_,e.symm ∘ sel,?_⟩,?_⟩
  · intro i j a b
    apply e.injective
    exact (Quotient.out_eq (e i)).symm.trans
      ((Quotient.sound (s := s) (a := (e i).out) (b := (e j).out) ⟨a,b⟩).trans
        (Quotient.out_eq (e j)))
  · intro x
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using p x
  · intro J hj B valid
    by_contra! bad
    exact hj.not_ge (small J B ⟨valid,bad⟩)

theorem receives_self (G : TGroup.{u}) : G.Receives G :=
  ⟨MonoidHom.id _,IsEmbedding.id⟩

theorem receipts_trans {X Y Z : TGroup.{u}} (a : X.Receives Y) (b : Y.Receives Z) :
    X.Receives Z := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  exact ⟨f.comp g,hf.comp hg⟩

def OrdinaryFamilies (κ : Cardinal.{u}) :=
  Reduced (allMetricClass κ) TGroup.Receives κ ∧
  Reduced (metricAbelianClass κ) TGroup.Receives κ ∧
  Reduced (abelianClass κ) TGroup.Receives κ ∧
  (∀ T, NontrivialVariety.{u} T → Reduced (metricClass κ T) TGroup.Receives κ) ∧
  ∀ p : ℝ, 2 < p → Reduced (Banach.Eligible κ p) Banach.Receives κ

theorem ordinary_families {κ θ : Cardinal.{u}} (hc : κ = 𝔠)
    (faces : IU179.FaceNumbers κ θ) (ht : θ ≤ κ) :
    Negative κ ∧ ExactLists κ ∧ OrdinaryFamilies κ := by
  have donor : IU179.Ordinary1795 κ θ := IU179.ordinary1795 hc faces ht
  have om : PrintedOmission κ θ := by
    apply receive_one_guest
    intro I H _ _ _ _ hi hw hh
    exact IU179.guests1795_iff.mp ((donor H hw hh).2 hi).2
  have hk := aleph0_le_continuum.trans_eq hc.symm
  have ex := exact_lists hk ht om.project
  refine ⟨none_universal hk ex,ex,reduce receives_self receipts_trans ex.1,
    reduce receives_self receipts_trans ex.2.1,reduce receives_self receipts_trans ex.2.2.1,
    fun T h => reduce receives_self receipts_trans (ex.2.2.2.1 T h),fun p hp => ?_⟩
  exact reduce (fun X => Banach.receives_iff.mpr (receives_self X.T))
    (fun a b => Banach.receives_iff.mpr (receipts_trans (Banach.receives_iff.mp a)
      (Banach.receives_iff.mp b))) (ex.2.2.2.2 p hp)

end IU1796.Selector

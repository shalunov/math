import IUActualSurvivalGround

/-! The parameter segment including all conditions, the generic itself
as predicate, and the actual old and new ordinal readings. -/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

variable (P : InternalForcing M) {G : Set P.Conditions} (hg : Generic P G)

theorem relative_segment (o : Height θ) (h : Points θ B C)
    (F : InternalForcing (levels B θ)) {H : Set F.Conditions} (g : Generic F H)
    {τ : ZFSet.{u}} (ht : τ ∈ levels B θ) (hn : HereditaryName F τ) (hγ : γ < θ) :
    ∃ b < θ, γ < b ∧ ∀ i : Ordinal.{u}, after C b i.toZFSet →
      ∃ (cp : F.carrier ∈ levels B i) (co : F.orderCode ∈ levels B i),
        let Q := restrict F (observed.transitive B i) cp co
        let D := extension Q H
        (∀ p : F.Conditions, p.val ∈ levels B i) ∧ τ ∈ levels B i ∧
        Generic Q H ∧ filterSet F H ∈ D ∧ val F H τ ∈ D ∧
        (∀ j : Ordinal.{u}, j.toZFSet ∈ D ↔ j < i) ∧
        Elementary (filterSet F H) D (filterSet F H) (extension F H) ∧
        Invariant (filterSet F H) (extension F H) D C ∧
        Elementary (val F H τ) D (val F H τ) (extension F H) ∧
        Elementary (val F H τ) (levels (val F H τ) i)
          (val F H τ) (levels (val F H τ) θ) ∧
        Invariant (val F H τ) (levels (val F H τ) θ) (levels (val F H τ) i) C := by
  let S := groundSchemes observed B o.lim h.cuts
  have gen := genericName_mem F S.check
  obtain ⟨b,hb,hi,par,_⟩ := parameters_below observed B o.lim h.cuts
    ⟨_,(observed.toZFSet_mem_iff _).mpr hγ⟩
    ![⟨_,F.carrier_mem⟩,⟨_,F.order_mem⟩,⟨_,ht⟩,⟨_,gen⟩]
  refine ⟨b,hb,(observed.toZFSet_mem_iff _).mp hi,fun i ci => ?_⟩
  have up := observed.monotone B (after_iff.mp ci).2.le
  have cp : F.carrier ∈ levels B i := up (par 0)
  have co : F.orderCode ∈ levels B i := up (par 1)
  have t : τ ∈ levels B i := up (par 2)
  have n : genericName F ∈ levels B i := up (par 3)
  have tr := observed.transitive B i
  have e := (h.2.2 _ ci.1).1
  obtain ⟨gf,fg,eg⟩ := lift_named F S g tr cp co n (hereditary_genericName F) e
  have tail : Invariant (val F H (genericName F)) (extension F H)
      (extension (restrict F tr cp co) H) C :=
    extension_tail (W := groundArena observed B o.lim) F S g tr cp co n e h.mem (h.2.2 _ ci.1).2
  erw [val_genericName F H g.nonempty] at fg eg tail
  obtain ⟨_,ht',et⟩ := lift_named F S g tr cp co t hn e
  exact ⟨cp,co,fun p => tr.mem_trans p.prop cp,t,gf,fg,ht',
    cut_ordinals o.lim h F g ci.1 cp co,eg,tail,et,
    at_point o.lim o.infinite h F g hn ci.1 cp co t⟩

include hg in
theorem old_code (Z : SetUniverse M) (s : Satisfies M) {τ : ZFSet.{u}} (ht : τ ∈ M)
    (hn : HereditaryName P τ) (hγ : γ.toZFSet ∈ M) :
    let θ := (ordinals M).rank
    ∃ d < θ, ∃ e ∈ M, Lists P d e ∧
      ∃ p : Seed M θ (parameters P τ γ d e),
        ∃ b < θ, γ < b ∧ p.C b.toZFSet ∧
        Presentation.carrier (parameters P τ γ d e) ∈ levels p.B b ∧
        ∃ (cp : P.carrier ∈ levels p.B θ) (co : P.orderCode ∈ levels p.B θ),
          let F := restrict P (observed.transitive p.B θ) cp co
          Generic F G ∧ HereditaryName F τ ∧ val F G τ = val P G τ ∧
          extension F G ⊆ extension P G := by
  let W := Z.world (groundTransitive P)
  have all := (sentence_iff W).mp s
  have U := W.ground all
  obtain ⟨q⟩ := all.forget.seed P.carrier_mem
  obtain ⟨d,hd,e,f,ls⟩ := ground_lists P U.height q.good q.small q.sub q.fixed
  have he := q.stages.subset W.tr U.height f
  obtain ⟨p⟩ := all.forget.seed (parameters_mem P Z.base ht hγ (W.index_mem hd) he)
  obtain ⟨a,ha,ca,_⟩ := carrier_early U.height p.good p.fixed
  obtain ⟨b,hb,l,t⟩ := p.good.2.1 _ (max_lt ha ((W.ord _).mp hγ))
  have tr := observed.transitive p.B W.θ
  have sub := p.stages.subset W.tr U.height
  obtain ⟨cp,co,_⟩ := packed_parameters P tr p.fixed
  exact ⟨d,hd,e,he,ls,p,b,hb,(max_lt_iff.mp l).2,t,
    observed.monotone p.B (max_lt_iff.mp l).1.le ca,cp,co,
    restrict_generic P tr cp co sub hg,(restrict_name P tr cp co _).mpr hn,
    restrict_val P tr cp co G τ,restrict_extension P tr cp co G sub⟩

end IU.CardinalFoundation.Survival

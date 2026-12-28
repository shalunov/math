import OldReals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {X T σ : ZFSet.{u}}

structure Entries (P : InternalForcing M) (X σ T : ZFSet.{u}) : Prop where
  mem : T ∈ M
  bound : X ∈ M
  hit : ∀ {G : Set P.Conditions}, Generic P G → ∀ x ∈ X,
    x ∈ val P G σ ↔ ∃ p ∈ G, pair x p.val ∈ T
  down : ∀ {x} {p q : P.Conditions}, P.le q p → pair x p.val ∈ T → pair x q.val ∈ T

include B in
theorem entries_exist (P : InternalForcing M) (hx : X ∈ M) (hs : σ ∈ M)
    (hn : HereditaryName P σ) : ∃ T, Entries P X σ T := by
  have b := B.axioms.basic.checkFragment P
  obtain ⟨F,hF,h⟩ := checkGraph P b hx
  have c := CheckFormula.correct P b.toGroundBase h.1
  have allx := (CheckFormula.entry P c (CheckFormula.canonical P b.toGroundBase h)).2.2
  let d := fun x p => ∃ a ∈ M, pair x a ∈ F ∧ DecisionFormula.Member M P.carrier P.orderCode p a σ
  let T := relation X P.carrier d
  have hm : T ∈ M := by
    apply B.rel hx P.carrier_mem
    unfold d
    apply existsGround
    apply Defin.conj
    · internal_def
    apply Defin.fm
    all_goals have u := P.carrier_mem
    all_goals have v := P.order_mem
    all_goals internal_def
  have k (x) (p : P.Conditions) : pair x p.val ∈ T ↔
      x ∈ X ∧ Force P p (Query P σ x) (.mem 0 1) := by
    unfold T
    rw [rel_mem]
    constructor
    · rintro ⟨u,_,a,_,e,l⟩
      rw [(CheckFormula.entry P c e).1] at l
      exact ⟨u,l⟩
    rintro ⟨u,l⟩
    have e := allx _ u
    exact ⟨u,p.property,_,(CheckFormula.entry P c e).2.1,e,l⟩
  refine ⟨T,hm,hx,?_,?_⟩
  · intro G g x u
    have w : val P G (checkName P x) ∈ val P G σ ↔
        ∃ p ∈ G, Force P p (Query P σ x) (.mem 0 1) :=
      forcing_truth B.axioms g (.mem 0 1) (query_names P B.axioms hs hn (B.transitive hx u))
    rw [val_checkName P G g.nonempty] at w
    simp only [k,u,true_and,w]
  intro x p q le m
  obtain ⟨u,t⟩ := (k x p).mp m
  exact (k x q).mpr ⟨u,force_mono B.axioms _
    (query_names P B.axioms hs hn (B.transitive hx u)) le t⟩

include B in
theorem Above.subsets (h : Above P R) {G : Set R.Conditions} (g : Generic R G)
    (hx : X ∈ M) {A} (ha : A ∈ extension P (restrictFilter P G)) (s : A ⊆ X) :
    A ∈ extension R G := by
  obtain ⟨σ,hs,hn,rfl⟩ := (mem_extension P _ A).mp ha
  obtain ⟨T,t⟩ := entries_exist B P hx hs hn
  obtain ⟨ρ,r⟩ := read_set P B.axioms hx t.mem
  obtain ⟨τ,k⟩ := h.reread B.axioms hx t.mem r
  have q := h.generic B.space g
  refine (mem_extension R G _).mpr ⟨τ,k.1,k.2.1,?_⟩
  rw [k.2.2 g]
  apply ZFSet.ext
  intro x
  rw [r.2.2 q]
  exact ⟨fun m => ⟨s m,(t.hit q x (s m)).mp m⟩,fun m => (t.hit q x m.1).mpr m.2⟩

include B in
theorem Above.no_collapse (h : Above P R) {G : Set R.Conditions} (g : Generic R G)
    (hx : X ∈ M) (w : NoCollapse R G X) : NoCollapse P (restrictFilter P G) X := by
  intro i hi σ hs hn f
  have ha := (mem_extension P (restrictFilter P G) _).mpr ⟨σ,hs,hn,rfl⟩
  have m := h.subsets B g (B.space.prod hx (B.transitive hx hi)) ha f.1.1
  obtain ⟨τ,ht,tn,e⟩ := (mem_extension R G _).mp m
  exact w _ hi _ ht tn (e ▸ f)


include B in
theorem second_stage {a b c t} (v : Levels M l a b c t) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    let N := extension D.prep (D.m3.left G)
    Next N omega a ∧ PowerSize N omega a ∧
    ∀ I ∈ M, Below M I omega → ∀ X ∈ M, ∀ F ∈ N, IsFunc I X F → F ∈ M := by
  have q := (D.m3.project (B.axioms.basic.checkFragment D.full).toGroundBase g).1
  have k := D.m3.above.no_collapse B g v.first.1 (first_no_collapse B v D g)
  rw [D.m3.project_eq g] at k
  exact ⟨(successor_iff B.axioms q v.first.2.1).mpr k,prep_CH B v D.m2 q,
    fun _ hi w _ hx _ hf => old_functions B v D.m2 q hi hx w hf⟩

end IU1634.Internal

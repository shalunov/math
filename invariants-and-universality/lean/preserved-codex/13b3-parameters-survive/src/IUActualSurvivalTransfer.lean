import IUActualSurvivalBridge
import IUActualSurvivalClosureCode
import IUActualSurvivalIndex

/-! Keeping the original indiscernibles above any named bound. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

open Inside

/-- Describe the ordinal class by satisfaction over sets only. -/
def described (θ : Ordinal.{u}) (D K f t z : ZFSet.{u}) :=
  (∃ j < θ, z = j.toZFSet) ∧ t ∈ z ∧
    ∃ i < θ, ∃ φ : language.Formula (Fin 2), syntaxCode φ = f ∧
      ∃ v : Fin 2 → ↥(levels D i), (v 0).val = z ∧ (v 1).val = K ∧
        @Formula.Realize language _ (structureOn D (levels D i)) _ φ v

def Uniform (M : ZFSet.{u}) (θ : Ordinal.{u}) (C : ZFSet.{u} → Prop) : Prop :=
  ∃ D ∈ M, ∃ K ∈ M, ∃ f ∈ M, ∃ t < θ, C = described θ D K f t.toZFSet

theorem Uniform.tail (h : Uniform M θ C) (up : M ⊆ N) (ha : a < θ) :
    Uniform N θ (after C a) := by
  obtain ⟨D,hD,K,hK,f,hf,t,ht,rfl⟩ := h
  refine ⟨_,up hD,_,up hK,_,up hf,_,max_lt ht ha,?_⟩
  funext z
  apply propext
  constructor
  · rintro ⟨⟨⟨j,hj,rfl⟩,h,r⟩,h'⟩
    exact ⟨⟨j,hj,rfl⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt
      (Ordinal.toZFSet_mem_toZFSet_iff.mp h) (Ordinal.toZFSet_mem_toZFSet_iff.mp h')),r⟩
  · rintro ⟨⟨j,hj,rfl⟩,h,r⟩
    obtain ⟨l,u⟩ := max_lt_iff.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    exact ⟨⟨⟨j,hj,rfl⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,r⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr u⟩

def Candidate (M : ZFSet.{u}) (θ : Ordinal.{u}) (x s : ZFSet.{u}) :=
  ∃ p : Certificate M θ x s, Uniform M θ p.C

def EverySet (M : ZFSet.{u}) (θ : Ordinal.{u}) :=
  ∀ x ∈ M, ∃ s, Candidate M θ x s

theorem EverySet.forget (all : EverySet M θ) : AllSharp M θ := by
  intro x hx
  obtain ⟨s,p,_⟩ := all x hx
  exact ⟨s,⟨p⟩⟩

variable (P : InternalForcing M) {G : Set P.Conditions} (hg : Generic P G)
  (U : Ground M θ) (all : EverySet M θ)

include U all hg in
theorem recode {τ e : ZFSet.{u}} {d : Ordinal.{u}}
    (ht : τ ∈ M) (hn : HereditaryName P τ) (hγ : γ < θ)
    (hd : d < θ) (he : e ∈ M) (ls : Lists P d e) :
    ∃ p : Seed (extension P G) θ (val P G τ),
      Uniform (extension P G) θ p.C ∧ Points θ (val P G τ) p.C ∧
      Stages (extension P G) θ (val P G τ) ∧ Blocks M θ p.C ∧
      filterSet P G ∈ levels p.B θ ∧
      ∀ j : Ordinal.{u}, p.C j.toZFSet → γ < j := by
  have o := U.height
  obtain ⟨_,p,defn⟩ := all _ (parameters_mem P U.base ht
    ((U.ord _).mpr hγ) ((U.ord _).mpr hd) he)
  have tr := observed.transitive p.B θ
  obtain ⟨cp,co,t,_,_,u⟩ := packed_parameters P tr p.fixed
  have sub := p.stages.subset (groundTransitive P) o
  let F := restrict P tr cp co
  have gf := restrict_generic P tr cp co sub hg
  have up := restrict_extension P tr cp co G sub
  let W := genericWorld observed p.B o.lim o.infinite p.good.cuts F gf t
  have vt : val P G τ ∈ W.X := (restrict_mem_iff P tr cp co G _).mpr ⟨_,t,hn,rfl⟩
  let Q := joinCode p.B p.δ d (indices P G d e)
  have hq : Q ∈ W.X := code_mem P G o p.good hg sub p.small hd p.sub cp co u
  have hδ := o.add _ p.small _ hd
  obtain ⟨σ,hs,ns,es⟩ := (mem_extension F G Q).mp hq
  obtain ⟨a,ha,ga,pa⟩ := preserved_points o.lim o.infinite p.good F gf t
    ((restrict_name P tr cp co τ).mpr hn) _ hγ
  rw [restrict_val] at pa
  obtain ⟨b,hb,_,pb⟩ := preserved_points o.lim o.infinite p.good F gf hs ns _ hδ
  rw [←es] at pb
  have hm := max_lt ha hb
  have qt := Points.further p.good.1 pb (le_max_right _ _) hm
  have xt := Points.further p.good.1 pa (le_max_left _ _) hm
  have bl := p.blocks.after hm
  have old := all_old P hg U all.forget
  obtain ⟨f,valmem⟩ := recover_value P G o qt p.small hd p.sub p.fixed ls rfl
  have stages (y : W.X) : Stages (extension P G) θ y.val :=
    fun _ hi => up (W.boundedFor y hi).2.1
  refine ⟨⟨Q,_,_,up hq,hδ,join_bound p.sub,valmem,stages ⟨_,hq⟩,qt,bl.mono old⟩,
    defn.tail old hm,xt,stages ⟨_,vt⟩,bl,f,?_⟩
  exact fun _ hj => ga.trans_lt (max_lt_iff.mp (after_iff.mp hj).2).1

include U all hg in
theorem candidate_above (hx : x ∈ extension P G) (hγ : γ < θ) :
    ∃ s, ∃ p : Certificate (extension P G) θ x s, Uniform (extension P G) θ p.C ∧
      γ < p.c ∧ Presentation.carrier x ∈ levels p.B p.c ∧
      Presentation.carrier x ⊆ levels p.B p.c ∧ filterSet P G ∈ levels p.B p.c := by
  obtain ⟨q⟩ := all.forget.seed P.carrier_mem
  obtain ⟨d,hd,e,h,ls⟩ := ground_lists P U.height q.good q.small q.sub q.fixed
  have he := q.stages.subset (groundTransitive P) U.height h
  obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension P G x).mp hx
  obtain ⟨p,hc,px,sx,bl,hf,lo⟩ := recode P hg U all ht hn hγ hd he ls
  obtain ⟨j,hj,t,_⟩ := carrier_early U.height p.good p.fixed
  obtain ⟨k,hk,g⟩ := (observed.limit_iff p.B U.height.lim _).mp hf
  obtain ⟨c,b,R,hr,high,r⟩ := bl.representatives p.good U.height.infinite _
    (max_lt p.small (max_lt hj hk))
  obtain ⟨dc,m⟩ := max_lt_iff.mp high
  obtain ⟨jc,kc⟩ := max_lt_iff.mp m
  have tc := observed.monotone p.B jc.le t
  have sub := (observed.transitive p.B c).subset_of_mem tc
  have cθ := p.good.lt r.1
  have bθ := p.good.lt r.2.1
  have di := extension_diagram P hg U all.forget p.code hr cθ bθ
  have dx := extension_diagram P hg U all.forget hx hr cθ bθ
  exact ⟨_,⟨p,c,b,R,dc,sub (Presentation.root_mem _),r,all_old P hg U all.forget hr,
    px,sx,di,dx,rfl⟩,hc,lo c r.1,tc,sub,observed.monotone p.B kc.le g⟩

include U all hg in
theorem preserve (x : ZFSet.{u}) (hx : x ∈ extension P G) :
    ∃ s, Candidate (extension P G) θ x s := by
  obtain ⟨s,p,h,_⟩ := candidate_above P hg U all hx U.height.infinite
  exact ⟨s,p,h⟩

include U all hg in
theorem extension_cover {y : ZFSet.{u}} (hx : x ∈ extension P G) (hy : y ∈ extension P G) :
    ∃ W : World.{u}, W.X ⊆ extension P G ∧ x ∈ W.X ∧ y ∈ W.X ∧ W.θ = θ ∧ W.level = levels := by
  obtain ⟨τ,hτ,ht,rfl⟩ := (mem_extension P G x).mp hx
  obtain ⟨σ,hσ,hs,rfl⟩ := (mem_extension P G y).mp hy
  obtain ⟨p⟩ := local_seed P U all.forget hτ hσ
  have tr := observed.transitive p.B θ
  obtain ⟨cp,co,t,_,_,s⟩ := packed_parameters P tr p.fixed
  have sub := p.stages.subset (groundTransitive P) U.height
  let F := restrict P tr cp co
  have gf := restrict_generic P tr cp co sub hg
  let W := genericWorld observed p.B U.height.lim U.height.infinite p.good.cuts F gf t
  exact ⟨W,restrict_extension P tr cp co G sub,
    (restrict_mem_iff P tr cp co G _).mpr ⟨_,t,ht,rfl⟩,
    (restrict_mem_iff P tr cp co G _).mpr ⟨_,s,hs,rfl⟩,rfl,rfl⟩

include U all hg in
theorem same_ordinals (a : Ordinal.{u}) : a.toZFSet ∈ extension P G ↔ a < θ := by
  refine ⟨fun ha => ?_,fun ha => all_old P hg U all.forget ((U.ord _).mpr ha)⟩
  obtain ⟨W,_,h,_,e,_⟩ := extension_cover P hg U all ha ha
  exact ((W.ord a).mp h).trans_eq e

end IU.CardinalFoundation.Survival

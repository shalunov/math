import IUActualSurvivalEnumeration
import IUActualSurvivalRealization

/-!
# From the good-indiscernibles formulation to arbitrary set sharps

One bounded ordinal code recovers the set. Only the ordinal code needs
an initial class of good indiscernibles. In the ground, neither blocks
nor diagrams, a second class, selectors, or correctness of a syntactic
interpreter need be given. The class is specified by a finite formula
on set structures with set parameters.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}


def OrdinalSharps (M : ZFSet.{u}) (θ : Ordinal.{u}) :=
  ∀ x ∈ M, ∃ B ∈ M, (∃ δ < θ, B ⊆ δ.toZFSet) ∧ x ∈ levels B θ ∧
    ∃ C, Uniform M θ C ∧ Points θ B C

theorem EverySet.ordinalSharps (h : EverySet M θ) : OrdinalSharps M θ := by
  intro x hx
  obtain ⟨_,p,t⟩ := h x hx
  exact ⟨p.B,p.code,⟨p.δ,p.small,p.sub⟩,p.fixed,p.C,t,p.good⟩

/-- The specialization of the name interpretation to an old parameter.
The one-element preorder has a unique filter and the check name evaluates
to the same set. No existence principle for generics is needed. -/
theorem Points.old_parameter (o : Height θ) (pts : Points θ B C)
    (hx : x ∈ levels B θ) :
    ∃ a < θ, Points θ x (Survival.after C a) := by
  let V := relativeWorld o pts
  let T : ZFSet.{u} := {∅}
  have ht : T ∈ levels B θ := V.singleton V.empty
  let P : InternalForcing (levels B θ) :=
    { down := fun hy hz => V.tr.mem_trans hz hy
      carrier := T
      orderCode := ZFSet.prod T T
      carrier_mem := ht
      order_mem := V.arena.base.prod ht ht
      order_sub := fun _ h => h
      refl := fun p => ZFSet.pair_mem_prod.mpr ⟨p.prop,p.prop⟩
      trans := fun {p q r} _ _ => ZFSet.pair_mem_prod.mpr ⟨p.prop,r.prop⟩ }
  let p : P.Conditions := ⟨∅,ZFSet.mem_singleton.mpr rfl⟩
  have g : Generic P Set.univ := by
    refine ⟨⟨p,trivial⟩,?_,fun _ _ _ _ => trivial,?_⟩
    · exact fun i j _ _ => ⟨p,trivial,ZFSet.pair_mem_prod.mpr ⟨p.prop,i.prop⟩,
        ZFSet.pair_mem_prod.mpr ⟨p.prop,j.prop⟩⟩
    · intro D _ _ dense
      obtain ⟨q,_,hq⟩ := dense p
      exact ⟨q,trivial,hq⟩
  obtain ⟨a,ha,_,h⟩ := preserved_points o.lim o.infinite pts P g
    (checkName_mem P V.schemes.check hx) (hereditary_checkName P x) _ o.infinite
  rw [val_checkName P _ g.nonempty] at h
  exact ⟨_,ha,h⟩

theorem Ambient.Covered.diagram {R : ZFSet.{u}} (cov : Ambient.Covered M θ)
    (hx : x ∈ M) (hr : R ∈ M) (hc : c < θ) (hb : b < θ) :
    Silver.DiagramSet x (levels x c) R (levels x b) ∈ M := by
  obtain ⟨V,up,l,r,e,t⟩ := cov hx hr
  let X : V.X := ⟨_,l⟩
  have stage (j : Ordinal.{u}) (hj : j < θ) : levels x j ∈ V.X := by
    rw [←t]
    exact (V.boundedFor X (hj.trans_eq e.symm)).2.1
  exact up (V.diagram_mem X ⟨_,stage _ hc⟩ ⟨_,r⟩ ⟨_,stage _ hb⟩)

/-- A cover by relative universes is a consequence of coding ordered pairs. -/
theorem covers_of_seeds (tr : M.IsTransitive) (b : GroundBase M) (o : Height θ)
    (h : ∀ x ∈ M, Nonempty (Seed M θ x)) : Ambient.Covered M θ := by
  intro x y hx hy
  obtain ⟨p⟩ := h _ (b.pair hx hy)
  let V := relativeWorld o p.good
  exact ⟨V,p.stages.subset tr o,(V.coords p.fixed).1,(V.coords p.fixed).2,rfl,rfl⟩

theorem AllSharp.covers (h : AllSharp M θ) (u : Ground M θ) (tr : M.IsTransitive) :
    Ambient.Covered M θ :=
  covers_of_seeds tr u.base u.height (fun _ => h.seed)

theorem Seed.complete (p : Seed M θ x) (o : Height θ) (cov : Ambient.Covered M θ)
    (hx : x ∈ M) :
    ∃ s, ∃ t : Certificate M θ x s, ∃ i < θ, t.C = after p.C i := by
  obtain ⟨a,ha,q⟩ := p.good.old_parameter o p.fixed
  have bl := p.blocks.after ha
  have pts := p.good.after ha
  obtain ⟨i,hi,l⟩ := (observed.limit_iff p.B o.lim _).mp p.fixed
  obtain ⟨c,b,R,hr,lo,r⟩ := bl.representatives pts o.infinite _ (max_lt p.small hi)
  obtain ⟨dc,ic⟩ := max_lt_iff.mp lo
  have hc := pts.lt r.1
  have hb := pts.lt r.2.1
  have cuts : Stages M θ x := by
    obtain ⟨V,up,h,_,e,t⟩ := cov hx hx
    intro j hj
    rw [←t]
    exact up (V.boundedFor ⟨_,h⟩ (hj.trans_eq e.symm)).2.1
  let t : Seed M θ x := ⟨p.B,p.δ,_,p.code,p.small,p.sub,p.fixed,p.stages,pts,bl⟩
  exact ⟨_,⟨t,c,b,R,dc,observed.monotone _ ic.le l,r,hr,q,cuts,
    cov.diagram p.code hr hc hb,cov.diagram hx hr hc hb,rfl⟩,a,ha,rfl⟩

namespace Ambient.World
variable (W : Ambient.World.{u})

theorem seeds (n : Ambient.Normal W.X W.tr) (h : OrdinalSharps W.X W.θ) :
    ∀ x ∈ W.X, ∃ p : Seed W.X W.θ x, Uniform W.X W.θ p.C := by
  intro x hx
  obtain ⟨P,hP,⟨δ,hδ,sub⟩,e,C,u,pts⟩ := h x hx
  exact ⟨⟨P,δ,C,hP,hδ,sub,e,W.stages ⟨_,hP⟩,pts,W.blocks_of_points n pts u⟩,u⟩

theorem sentence_of_ordinalSharps (n : Ambient.Normal W.X W.tr) (h : OrdinalSharps W.X W.θ) :
    Satisfies W.X := by
  have seeds := W.seeds n h
  obtain ⟨z,_⟩ := seeds _ W.empty
  have o : Height W.θ := ⟨W.lim,W.infinite,fun _ l _ r => z.blocks.add_closed W.lim l r⟩
  have cov := covers_of_seeds W.tr W.base o (fun x hx => ⟨(seeds x hx).choose⟩)
  apply (sentence_iff W).mpr
  intro x hx
  obtain ⟨p,u⟩ := seeds x hx
  obtain ⟨s,t,i,hi,eq⟩ := p.complete o cov hx
  refine ⟨s,t,?_⟩
  rw [eq]
  exact u.tail (fun _ h => h) hi

end Ambient.World

theorem SetUniverse.sentence_iff_ordinalSharps (Z : SetUniverse M) (tr : M.IsTransitive) :
    Satisfies M ↔ OrdinalSharps M (ordinals M).rank := by
  let W := Z.world tr
  exact ⟨fun h => ((sentence_iff W).mp h).ordinalSharps,
    W.sentence_of_ordinalSharps (Z.normal tr)⟩

end IU.CardinalFoundation.Survival

import IUActualSurvivalCode
import IUActualSurvivalBlocks

/-!
An ordinal presentation for a set parameter, and the small diagram of
a proper class of good indiscernibles. Each bounded stage and block
belongs to the model. The class itself is never a set parameter.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

/-- All the indicated levels are sets of the indicated model. -/
def Stages (M : ZFSet.{u}) (θ : Ordinal.{u}) (B : ZFSet.{u}) :=
  ∀ i < θ, levels B i ∈ M

theorem Stages.subset (h : Stages M θ B) (tr : M.IsTransitive) (o : Height θ) :
    levels B θ ⊆ M := by
  intro z hz
  obtain ⟨i,hi,t⟩ := (observed.limit_iff _ o.lim _).mp hz
  exact tr.mem_trans t (h i hi)

/-- Giving a code here requires literal recovery of the original set
in the hierarchy. Hence it also recovers every member of its transitive closure. -/
structure Seed (M : ZFSet.{u}) (θ : Ordinal.{u}) (x : ZFSet.{u}) where
  B : ZFSet.{u}
  δ : Ordinal.{u}
  C : ZFSet.{u} → Prop
  code : B ∈ M
  small : δ < θ
  sub : B ⊆ δ.toZFSet
  fixed : x ∈ levels B θ
  stages : Stages M θ B
  good : Points θ B C
  blocks : Blocks M θ C

/-- A complete EM diagram on a bounded elementary cut with representatives
for every finite order pattern. Use the same points on the ordinal code
and on the actual set predicate. -/
structure Certificate (M : ZFSet.{u}) (θ : Ordinal.{u}) (x s : ZFSet.{u})
    extends Seed M θ x where
  c : Ordinal.{u}
  b : Ordinal.{u}
  R : ZFSet.{u}
  low : δ < c
  early : x ∈ levels B c
  reps : Silver.Representatives C c b R
  inModel : R ∈ M
  decoded : Points θ x C
  cuts : Stages M θ x
  companion : Silver.DiagramSet B (levels B c) R (levels B b) ∈ M
  internal : s ∈ M
  signed : s = Silver.DiagramSet x (levels x c) R (levels x b)

def Sharp (M : ZFSet.{u}) (θ : Ordinal.{u}) (x s : ZFSet.{u}) : Prop :=
  Nonempty (Certificate M θ x s)

def AllSharp (M : ZFSet.{u}) (θ : Ordinal.{u}) :=
  ∀ x ∈ M, ∃ s, Sharp M θ x s

theorem AllSharp.seed (h : AllSharp M θ) (hx : x ∈ M) : Nonempty (Seed M θ x) := by
  obtain ⟨_,⟨p⟩⟩ := h x hx
  exact ⟨p.toSeed⟩

theorem Points.further (ord : ∀ z, C z → ∃ i < θ, z = i.toZFSet) (h : Points θ B (Survival.after C a)) (le : a ≤ b) (hb : b < θ) :
    Points θ B (Survival.after C b) := by
  have sub : ∀ z, Survival.after C b z → Survival.after C a z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := ord z hz.1
    exact after_iff.mpr ⟨hz.1,le.trans_lt (after_iff.mp hz).2⟩
  refine ⟨fun z hz => h.1 _ (sub _ hz),?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,t,u⟩ := h.2.1 _ (max_lt hb hi)
    exact ⟨j,hj,(max_lt_iff.mp t).2,after_iff.mpr ⟨u.1,(max_lt_iff.mp t).1⟩⟩
  · intro i hi
    obtain ⟨e,t⟩ := h.2.2 i (sub _ hi)
    exact ⟨e,Invariant.shrink t sub⟩

/-- The ambient ground axioms here are the ordinary elementary set
operations, height and ordinal readings. -/
structure Ground (M : ZFSet.{u}) (θ : Ordinal.{u}) : Prop where
  base : GroundBase M
  height : Height θ
  ord : ∀ i : Ordinal.{u}, i.toZFSet ∈ M ↔ i < θ

variable (P : InternalForcing M) {G : Set P.Conditions} (hg : Generic P G)
  (U : Ground M θ) (all : AllSharp M θ)

theorem groundTransitive (P : InternalForcing M) : M.IsTransitive :=
  fun _ hz _ hy => P.down hz hy

/- Embed any finite list of parameters and any hereditary name into a
single relative ground. It suffices to use one arbitrary extra set K,
which can itself be an ordered tuple. -/
include U all in
theorem local_seed {τ K : ZFSet.{u}} (ht : τ ∈ M) (hk : K ∈ M) :
    Nonempty (Seed M θ (parameters P τ 0 0 K)) := by
  have z := (U.ord 0).mpr ((show (0 : Ordinal.{u}) < ω from Ordinal.omega0_pos).trans
    U.height.infinite)
  exact all.seed (parameters_mem P U.base ht z z hk)

include U all hg in
theorem all_old : M ⊆ extension P G := by
  intro x hx
  obtain ⟨p⟩ := local_seed P U all hx hx
  have tr := observed.transitive p.B θ
  obtain ⟨cp,co,t,_⟩ := packed_parameters P tr p.fixed
  have sub := p.stages.subset (groundTransitive P) U.height
  let F := restrict P tr cp co
  have gf := restrict_generic P tr cp co sub hg
  exact restrict_extension P tr cp co G sub
    (ground_subset F (groundSchemes observed p.B U.height.lim p.good.cuts).check gf t)

include U all hg in
theorem extension_diagram {R : ZFSet.{u}} (hx : x ∈ extension P G) (hr : R ∈ M)
    (hc : c < θ) (hb : b < θ) :
    Silver.DiagramSet x (levels x c) R (levels x b) ∈ extension P G := by
  obtain ⟨τ,hτ,hn,rfl⟩ := (mem_extension P G x).mp hx
  obtain ⟨p⟩ := local_seed P U all hτ hr
  have tr := observed.transitive p.B θ
  obtain ⟨cp,co,t,_,_,r⟩ := packed_parameters P tr p.fixed
  have sub := p.stages.subset (groundTransitive P) U.height
  let F := restrict P tr cp co
  have gf := restrict_generic P tr cp co sub hg
  let W := genericWorld observed p.B U.height.lim U.height.infinite p.good.cuts F gf t
  have h : val P G τ ∈ W.X := (restrict_mem_iff P tr cp co G _).mpr ⟨_,t,hn,rfl⟩
  have u : R ∈ W.X := ground_subset F (groundSchemes observed p.B U.height.lim p.good.cuts).check gf r
  let X : W.X := ⟨_,h⟩
  exact restrict_extension P tr cp co G sub
    (W.diagram_mem X ⟨_,(W.boundedFor X hc).2.1⟩ ⟨_,u⟩ ⟨_,(W.boundedFor X hb).2.1⟩)

end IU.CardinalFoundation.Survival

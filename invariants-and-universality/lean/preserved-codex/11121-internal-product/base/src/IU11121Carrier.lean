import IU11121Embedding
import CohenSubordinalCollapse16410

/-! Fix the operations on the quotient. The constants are the actual
ground images. No cardinal preservation is assumed. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

noncomputable def pair (a b : g.Domain) := (pairing_quotient V.laws g a b).choose

def edge (f x y : g.Domain) := g.mem (pair g (pair g x x) (pair g x y)) f

open scoped Classical in
noncomputable def app (f x : g.Domain) : g.Domain :=
  if h : ∃! y, edge g f x y then h.exists.choose else check A g V.empty

noncomputable def target : Sets.{0} where
  obj := g.Domain
  mem := g.mem
  empty := check A g V.empty
  pair := pair g
  sUnion := fun x => (union A g x).choose
  power := fun x => (power A g x).choose
  app := app A g
  omega := check A g V.omega
  omegaOne := check A g V.omegaOne
  omegaTwo := check A g V.omegaTwo
  K := check A g V.K

theorem old_empty (x : g.Domain) : ¬ g.mem x (check A g V.empty) := by
  intro m
  obtain ⟨y,hy,_⟩ := (old_members A g _ _).mp m
  exact V.laws.empty_spec y hy

theorem ops : ValOperations (target A g) := by
  refine ⟨extensional A g,fun a b => (pairing_quotient V.laws g a b).choose_spec,?_⟩
  intro f x y hit only
  have h : ∃! z, edge g f x z := ⟨y,hit,only⟩
  change app A g f x = y
  unfold app
  rw [dite_eq_left h]
  exact only _ h.exists.choose_spec

theorem fragment : Weak.Fragment (target A g) := by
  refine ⟨ops A g,old_empty A g,fun a => (union A g a).choose_spec,?_,
    separation A g,replacement A g⟩
  intro x ne
  apply foundation A g x
  by_contra none
  apply ne
  apply extensional A g
  intro z
  exact iff_of_false (fun m => none ⟨z,m⟩) (old_empty A g _)

theorem old_pair (x y : V.obj) :
    check A g (V.pair x y) = (target A g).pair (check A g x) (check A g y) := by
  apply extensional A g
  intro z
  apply (old_members A g _ z).trans
  apply Iff.trans _ ((ops A g).pair_spec _ _ _).symm
  constructor
  · rintro ⟨w,m,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem old_ordered (x y : V.obj) :
    check A g (V.ordered x y) = (target A g).ordered (check A g x) (check A g y) := by
  unfold Sets.ordered Sets.singleton
  rw [old_pair,old_pair,old_pair]

theorem old_edge (f x y : V.obj) :
    (target A g).atPair (check A g f) (check A g x) (check A g y) ↔ V.atPair f x y := by
  unfold Sets.atPair
  rw [← old_ordered]
  exact old_iff A g _ _

theorem old_trans {x : V.obj} (h : V.isTrans x) : (target A g).isTrans (check A g x) := by
  intro u m z n
  obtain ⟨a,ha,rfl⟩ := (old_members A g x u).mp m
  obtain ⟨b,hb,rfl⟩ := (old_members A g a z).mp n
  exact (old_iff A g _ _).mpr (h a ha b hb)

theorem old_ordinal {x : V.obj} (h : V.Ordinal x) : (target A g).Ordinal (check A g x) := by
  refine ⟨old_trans A g h.1,?_,?_⟩
  · intro u m
    obtain ⟨a,ha,rfl⟩ := (old_members A g x u).mp m
    exact old_trans A g (h.2.1 a ha)
  · intro u v m n
    obtain ⟨a,ha,rfl⟩ := (old_members A g x u).mp m
    obtain ⟨b,hb,rfl⟩ := (old_members A g x v).mp n
    rcases h.2.2 a b ha hb with rfl|l|r
    · exact .inl rfl
    · exact .inr (.inl ((old_iff A g _ _).mpr l))
    · exact .inr (.inr ((old_iff A g _ _).mpr r))

theorem old_union (x : V.obj) :
    check A g (V.sUnion x) = (target A g).sUnion (check A g x) := by
  apply extensional A g
  intro z
  apply (old_members A g _ z).trans
  apply Iff.trans _ ((fragment A g).union_spec _ _).symm
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨a,ha,hw⟩ := (V.laws.union_spec _ _).mp m
    exact ⟨check A g a,(old_iff A g _ _).mpr ha,(old_iff A g _ _).mpr hw⟩
  · rintro ⟨u,m,n⟩
    obtain ⟨a,ha,rfl⟩ := (old_members A g _ _).mp m
    obtain ⟨b,hb,rfl⟩ := (old_members A g _ _).mp n
    exact ⟨b,(V.laws.union_spec _ _).mpr ⟨a,ha,hb⟩,rfl⟩

theorem old_succ (x : V.obj) :
    check A g (V.succ x) = (target A g).succ (check A g x) := by
  unfold Sets.succ Sets.singleton
  rw [old_union,old_pair,old_pair]

theorem infinity :
    (target A g).inductiveSet (check A g V.omega) ∧
    ∀ a, (target A g).inductiveSet a → (target A g).sub (check A g V.omega) a := by
  refine ⟨⟨(old_iff A g _ _).mpr V.laws.infinity.1.1,?_⟩,?_⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := (old_members A g _ _).mp hu
    rw [← old_succ]
    exact (old_iff A g _ _).mpr (V.laws.infinity.1.2 a ha)
  · intro B h x hx
    by_contra bad
    obtain ⟨C,c⟩ := separation A g (.imp (.mem 0 1) .bot) (fun _ => B) (check A g V.omega)
    have cut (u : g.Domain) : g.mem u C ↔ g.mem u (check A g V.omega) ∧ ¬ g.mem u B := c u
    obtain ⟨u,uc,minimal⟩ := foundation A g C ⟨x,(cut _).mpr ⟨hx,bad⟩⟩
    obtain ⟨uω,no⟩ := (cut u).mp uc
    obtain ⟨i,hi,rfl⟩ := (old_members A g _ _).mp uω
    rcases V.pred i hi with rfl|⟨j,hj,rfl⟩
    · exact no h.1
    have small := (old_iff A g _ _).mpr ((V.mem_succ j j).mpr (.inr rfl))
    have inside : g.mem (check A g j) B := Classical.byContradiction fun n =>
      minimal _ small ((cut _).mpr ⟨(old_iff A g _ _).mpr hj,n⟩)
    rw [old_succ] at no
    exact no (h.2 _ inside)

end IU11121.Extension

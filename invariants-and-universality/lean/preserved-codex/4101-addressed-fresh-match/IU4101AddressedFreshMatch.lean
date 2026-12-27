import IU4101FreeFreshMatch
import IU4101PhysicalChildFiber

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101ActualAddressDepth IU4101LimitLocation IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension
open IU4101ConeSupport IU4101FreshScalar IU4101PhysicalConeAction IU4101PhysicalChildFiber
open IU4101FrozenAncestors IU4102.Native Classical
noncomputable section
namespace IU4101AddressedFreshMatch
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 160000000
set_option maxRecDepth 28000

theorem physical_child_parent {P : RawPlan M} {L W u i t : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a) {d : N M}
    (qu : IU4102.rel L u d.v t) (du : IU4102.rel L u (S d).v i) (k l : N M) :
    let p := slotWord W t k
    let q := slotNumber W i p (S d) l
    PhysicalParent M.omega P.a L W i q.v t k.v := by
  let p := slotWord W t k
  let q := slotNumber W i p (S d) l
  obtain ⟨g,gW,_,_,_⟩ := trees.words.slots u d.v t (S d).v ua qu (original_succ d)
  obtain ⟨f,fW,_,_,_⟩ := trees.words.slots u (S d).v i (S (S d)).v ua du (original_succ (S d))
  obtain ⟨gp,hp⟩ := slot_word_read trees ua qu k
  obtain ⟨r,_,cut,rq⟩ := ((actual_child_fiber P.H trees.words ua du gp).2 q).mp ⟨l,rfl⟩
  rw [word_bank_read trees.words gW] at hp
  rw [word_bank_read trees.words fW] at rq
  exact ⟨(S d).v,d.v,r,p,f,g,⟨u,ua,(S d).ok,d.ok,original_succ d,du,qu⟩,fW,rq,cut,gW,hp⟩

def Covered (P : RawPlan M) (L W : M.obj) (w r l : N M) :=
  ∀ u : M.obj, M.mem u P.a → ∀ (d h b : N M), active P h →
    IU4102.rel L u d.v (rank P.I h) →
    DescendsThrough L W u (rank P.I h) d b (rank P.I r) l →
    cp h b = cp r l ∨ TargetUsed w (cp h b)

/-- Actual parent setup for one addressed target. Its strict parent
has already been visited in the true sorted demand roster. Return
the original source parent word matching that previous target
parent, and furnish an actual closed append for any legal fresh
source child under just that word. -/
theorem addressed_fresh_match {P : RawPlan M} {L W U u : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {w r d l : N M} (ar : active P r) (di : IU4102.rel L u d.v (rank P.I r))
    (act : TreeAction M.omega P.a L W U) (cl : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (tl : ¬ TargetUsed w (cp r l)) (covered : Covered P L W w r l) :
    ∃ p : M.obj, IU4103.maps p d.v M.omega ∧
      ∀ j : N M, let k := slotNumber W (rank P.I r) p d j
        ¬ SourceUsed w (cp r k) →
        let m := appendPair w (cp r k) (cp r l)
        Pre w m ∧ ClosedShape P L W m ∧
          ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V m := by
  have go (k : N M) (fresh : ¬ SourceUsed w (cp r k))
      (ready : d = 0 ∨ ∃ (i : M.obj) (p q : N M), PhysicalParent M.omega P.a L W (rank P.I r) k.v i p.v ∧
        PhysicalParent M.omega P.a L W (rank P.I r) l.v i q.v ∧ IU4102.rel U i p.v q.v) :
      Pre w (appendPair w (cp r k) (cp r l)) ∧ ClosedShape P L W (appendPair w (cp r k) (cp r l)) ∧
        ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V (appendPair w (cp r k) (cp r l)) := by
    obtain ⟨V,v,done⟩ := actual_addressed_step trees ua ar di act com cl.2.1 (fun _ _ h => cl.1.2.1 _ _ h)
      fresh tl ready
    refine ⟨append_pre _ _ _,closed_append_from_action v cl ar done ?_,V,v,done⟩
    intro i ia ii u ua n h b ah uh desc
    rw [lo_cp] at ii
    rw [hi_cp] at desc
    have eq := (active_read ii).1
    rw [← eq] at desc
    exact covered u ua n h b ah uh desc
  by_cases zr : d = 0
  · obtain ⟨gp,_⟩ := slot_in_prefix_fiber trees ua di l
    exact ⟨_,gp,fun j h => go _ h (.inl zr)⟩
  · obtain ⟨e,i,q,de,ei,ia,parent⟩ := exact_parent_exists trees ua d di l zr
    subst d
    obtain ⟨eq,ai⟩ := rank_index_actual ia
    have desc := physical_parent_is_ancestor trees ua rfl di ei parent
    rw [← eq] at desc
    have ei' : IU4102.rel L u e.v (rank P.I (rankIndex P i)) := eq.symm ▸ ei
    have different : cp (rankIndex P i) q ≠ cp r l := by
      intro cpEq
      have re := (cp_inj cpEq).1
      have b := ei'
      rw [re] at b
      have es := (trees.spaced.noOverlap u u e.v (S e).v (rank P.I r) ua ua b di).2
      exact ne_of_lt (next e) (N.ext es)
    obtain ⟨src,oldSrc⟩ := (covered u ua e (rankIndex P i) q ai ei' desc).resolve_left different
    let k := hi src
    have ir : lo src = rankIndex P i := (cl.1.2.1 _ _ oldSrc).trans (lo_cp _ _)
    have isrc : IU4102.val P.I i (lo src).v := by
      rw [ir]
      change IU4102.val P.I (rank P.I (rankIndex P i)) (rankIndex P i).v at ai
      simpa only [eq] using ai
    have m := com src (cp (rankIndex P i) q) oldSrc i ia isrc
    rw [hi_cp] at m
    let p := slotWord W i k
    have gp := (slot_word_read trees ua ei k).1
    refine ⟨p,gp,fun j fresh => go _ fresh (.inr ⟨i,k,q,?_,parent,m⟩)⟩
    exact physical_child_parent trees ua ei di k j

end IU4101AddressedFreshMatch

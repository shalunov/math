import IU4101ConeSupport
import IU4101TreeActionCompose
import IU4101FreeSlotAction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FrozenAncestors IU4101LimitLocation IU4101ActualRankQueries IU4101PhysicalChildFiber IU4101PhysicalConeAction IU4101ConeSupport
open IU4101FreeSlotAction IU4101TreeActionCompose IU4101SingleMatching IU4101SingleTreeDock IU4101SubtreeWordSwap IU4102.Native Classical
noncomputable section
namespace IU4101FiniteTreeExtension
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 19000

def TargetUsed (w j : N M) := ∃ k, Meets w k j

/-- Literal ancestor closure on old standard-side physical slots:
a matched descendant forces membership of every prefix word's
ranked physical slot, including ranks on other relevant branches. -/
def TargetClosed (P : RawPlan M) (L W : M.obj) (w : N M) :=
  ∀ p q : N M, Meets w p q → ∀ i, M.mem i P.a → IU4102.val P.I i (lo p).v →
    ∀ u : M.obj, M.mem u P.a → ∀ (n h b : N M), active P h →
      IU4102.rel L u n.v (rank P.I h) →
      DescendsThrough L W u (rank P.I h) n b i (hi q) →
      TargetUsed w (cp h b)

theorem flip_left (x y : N M) : flipDigit x y x = y := by simp [flipDigit]

/-- One actual new sibling match, with all the previously closed
physical matches still in force. This is the data-free extension
move in the printed arbitrary-Core argument. -/
theorem actual_sibling_extension {P : RawPlan M} {L W u parent U : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {r : N M} (ar : active P r) {n : N M}
    (atN : IU4102.rel L u n.v (rank P.I r)) (g0 : IU4103.maps parent n.v M.omega)
    (act : TreeAction M.omega P.a L W U) {w k : N M}
    (previous : Completes P.a P.I U w) (closed : TargetClosed P L W w)
    (x y : N M)
    (current : IU4102.rel U (rank P.I r) k.v (slotNumber W (rank P.I r) parent n x).v)
    (unusedX : ¬ TargetUsed w (cp r (slotNumber W (rank P.I r) parent n x)))
    (unusedY : ¬ TargetUsed w (cp r (slotNumber W (rank P.I r) parent n y))) :
    ∃ V : M.obj, TreeAction M.omega P.a L W V ∧
      Completes P.a P.I V (appendPair w (cp r k) (cp r (slotNumber W (rank P.I r) parent n y))) := by
  let B := actionGraph P.a L W u parent n x y
  let v := compose P.a U B
  obtain ⟨b,bt⟩ := actual_subtree_swap P.H trees ua parent n x y
  obtain ⟨gt,eq⟩ := actual_compose act b
  have old : Completes P.a P.I v w := by
    intro p q pq i ia ip
    have ui := previous p q pq i ia ip
    have fix := fixes_off_cones P.H trees ua atN g0 x y i (hi q)
      (fun dx => unusedX (closed p q pq i ia ip u ua n r _ ar atN dx))
      (fun dy => unusedY (closed p q pq i ia ip u ua n r _ ar atN dy))
    exact (eq i _ _).mpr ⟨_,ui,(bt i ia _ _).mpr fix⟩
  have rb := active_mem ar
  have xy := swap_moves_children P.H trees ua atN g0 x y x
  rw [flip_left] at xy
  have new : IU4102.rel v (rank P.I r) k.v (slotNumber W (rank P.I r) parent n y).v :=
    (eq _ _ _).mpr ⟨_,current,(bt _ rb _ _).mpr xy⟩
  refine ⟨v,gt,?_⟩
  intro p q pq j ja jidx
  rcases (meets_append _ _ _ _ _).mp pq with h|⟨rfl,rfl⟩
  · exact old p q h j ja jidx
  · rw [lo_cp] at jidx
    have e := (active_read (P:=P) (r:=r) jidx).1
    rwa [hi_cp,hi_cp,←e]


theorem flip_fixed {x y k : N M} (hx : k ≠ x) (hy : k ≠ y) :
    flipDigit x y k = k := by simp [flipDigit,hx,hy]

/-- Free-rank one-slot move with the entire original prior finite
matching preserved, without any extra incidence/payload hypothesis. -/
theorem actual_free_extension {P : RawPlan M} {L W U : M.obj} {r : N M}
    (ar : active P r) (fr : unaddressed P.a L (rank P.I r))
    (act : TreeAction M.omega P.a L W U) {w k : N M}
    (previous : Completes P.a P.I U w)
    (same : ∀ p q : N M, Meets w p q → SameRank p q)
    (x y : N M)
    (current : IU4102.rel U (rank P.I r) k.v x.v)
    (unusedX : ¬ TargetUsed w (cp r x)) (unusedY : ¬ TargetUsed w (cp r y)) :
    ∃ V : M.obj, TreeAction M.omega P.a L W V ∧
      Completes P.a P.I V (appendPair w (cp r k) (cp r y)) := by
  let B := transposeBank P.a (rank P.I r) x y
  let v := compose P.a U B
  obtain ⟨b,bt⟩ := actual_free_transpose (W:=W) fr x y
  obtain ⟨gt,eq⟩ := actual_compose act b
  have old : Completes P.a P.I v w := by
    intro p q pq i ia ip
    have ui := previous p q pq i ia ip
    refine (eq _ _ _).mpr ⟨_,ui,(bt _ ia _ _).mpr ?_⟩
    by_cases e : i = rank P.I r
    · have lp : lo p = r := N.ext (IU4103.unique P.index (e ▸ ip) ar)
      have lq : lo q = r := (same p q pq).symm.trans lp
      have qf : q = cp r (hi q) := (IU4101DenseMixed.pair_split q).symm.trans
        (congrArg (fun a => cp a (hi q)) lq)
      have nx : hi q ≠ x := fun h => unusedX ⟨p,(qf.trans (congrArg (cp r) h)) ▸ pq⟩
      have ny : hi q ≠ y := fun h => unusedY ⟨p,(qf.trans (congrArg (cp r) h)) ▸ pq⟩
      exact (ite_eq_left e).trans (flip_fixed nx ny)
    · exact ite_eq_right e
  have rb := active_mem ar
  have new : IU4102.rel v (rank P.I r) k.v y.v :=
    (eq _ _ _).mpr ⟨_,current,(bt _ rb _ _).mpr ((ite_eq_left rfl).trans (flip_left _ _))⟩
  refine ⟨v,gt,?_⟩
  intro p q pq i ia ii
  rcases (meets_append _ _ _ _ _).mp pq with h|⟨rfl,rfl⟩
  · exact old p q h i ia ii
  · rw [lo_cp] at ii
    have e := (active_read (P:=P) (r:=r) ii).1
    rwa [hi_cp,hi_cp,←e]

/-- Every genuine occupied physical slot is represented by the
actual last digit and its canonical preceding word. -/
theorem slot_in_prefix_fiber {P : RawPlan M} {L W u : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {r : N M} {d : N M} (dr : IU4102.rel L u d.v (rank P.I r)) (k : N M) :
    let q := slotWord W (rank P.I r) k
    let p := initial q d
    let x := asN M (read M q d.v)
    IU4103.maps p d.v M.omega ∧ slotNumber W (rank P.I r) p d x = k := by
  obtain ⟨gq,q⟩ := slot_word_read trees ua dr k
  obtain ⟨gp,_⟩ := initial_read gq (le_of_lt (next d))
  refine ⟨gp,?_⟩
  let p := initial (slotWord W (rank P.I r) k) d
  let x := asN M (read M (slotWord W (rank P.I r) k) d.v)
  have w := initial_is_child P.H gq (show d ≤ d from .inl rfl) p rfl
  have eq : initial (slotWord W (rank P.I r) k) (S d) = slotWord W (rank P.I r) k := by
    apply IU4101TargetRows.old_graph_eq_read P.H
      (initial_read gq (show S d ≤ S d from .inl rfl)).1 gq
    intro j hj
    let z : N M := ⟨j,IU311Internal.bounded_nat (S d) j hj⟩
    exact (initial_read gq (show S d ≤ S d from .inl rfl)).2 z hj
  change slotNumber W (rank P.I r) p d x = k
  rw [eq] at w
  obtain ⟨c,rc,gc,_,_⟩ := trees.words.slots u d.v (rank P.I r) (S d).v ua dr (original_succ d)
  have ec := word_bank_read trees.words rc
  rw [slotNumber,←w,ec]
  rw [ec] at q
  rw [read_old gc q,asN_v]


theorem read_physical_parent {P : RawPlan M} {L W u : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {i j : M.obj} {d k l : N M} (di : IU4102.rel L u d.v i)
    (p : PhysicalParent M.omega P.a L W i k.v j l.v) :
    ∃ e : N M, IU4102.rel L u e.v j ∧
      IU4102.val (wordBank W j) (initial (slotWord W i k) d) l.v := by
  obtain ⟨f,e,h,v,b,c,⟨t,ta,fw,ew,ef,tf,te⟩,ib,kh,cut,jc,jv⟩ := p
  obtain ⟨eU,eD⟩ := trees.spaced.noOverlap t u f d.v i ta ua tf di
  subst t; subst f
  obtain ⟨t,ti,gt,_,inj⟩ := trees.words.slots u d.v i (S d).v ua di (original_succ d)
  have eq := trees.words.distinct _ _ _ ib ti
  subst t
  have bw := (slot_word_read trees ua di k).2
  rw [word_bank_read trees.words ib] at bw
  have e₀ := inj _ _ _ bw kh
  rw [←e₀] at cut
  have same := IU4103.pastUnique P.H
    (initial_past (slot_word_read trees ua di k).1 (le_of_lt (next _))) cut
  let e' : N M := ⟨e,ew⟩
  refine ⟨e',te,?_⟩
  rwa [same,word_bank_read trees.words jc]

theorem common_parent_prefix {P : RawPlan M} {L W u : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {i j : M.obj} {d k l v : N M} (di : IU4102.rel L u d.v i)
    (p : PhysicalParent M.omega P.a L W i k.v j v.v)
    (q : PhysicalParent M.omega P.a L W i l.v j v.v) :
    initial (slotWord W i k) d = initial (slotWord W i l) d := by
  obtain ⟨e,ej,h⟩ := read_physical_parent trees ua di p
  obtain ⟨_,_,h'⟩ := read_physical_parent trees ua di q
  obtain ⟨b,bj,_,_,inj⟩ := trees.words.slots u e.v j (S e).v ua ej (original_succ e)
  rw [word_bank_read trees.words bj] at h h'
  exact inj _ _ _ h h'

theorem root_common_prefix {P : RawPlan M} {L W u : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {i : M.obj} (di : IU4102.rel L u (0 : N M).v i) (k l : N M) :
    initial (slotWord W i k) 0 = initial (slotWord W i l) 0 := by
  have z : (0 : N M) ≤ S 0 := le_of_lt (next _)
  apply IU4101TargetRows.old_graph_eq_read P.H
    (initial_read (slot_word_read trees ua di k).1 z).1
    (initial_read (slot_word_read trees ua di l).1 z).1
  intro j hj
  exact (M.empty_spec j hj).elim

def SourceUsed (w j : N M) := ∃ k, Meets w j k

/-- At an actual newly matched address node, either this is a tree
root, or its original parent has already been matched to the
required parent. The temporary same-carrier action can therefore
be refined to the wanted child while retaining the earlier closed
finite roster. Current image and the two child digits are derived
from the actual maps, not supplied as a placement hypothesis. -/
theorem actual_addressed_step {P : RawPlan M} {L W u U : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {r : N M} (ar : active P r) {d : N M} (di : IU4102.rel L u d.v (rank P.I r))
    (act : TreeAction M.omega P.a L W U) {w k l : N M}
    (previous : Completes P.a P.I U w) (closed : TargetClosed P L W w)
    (same : ∀ p q : N M, Meets w p q → SameRank p q)
    (freshFrom : ¬ SourceUsed w (cp r k)) (freshTo : ¬ TargetUsed w (cp r l))
    (parentReady : d = 0 ∨ ∃ (i : M.obj) (p q : N M),
      PhysicalParent M.omega P.a L W (rank P.I r) k.v i p.v ∧
      PhysicalParent M.omega P.a L W (rank P.I r) l.v i q.v ∧ IU4102.rel U i p.v q.v) :
    ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V (appendPair w (cp r k) (cp r l)) := by
  have ra := active_mem ar
  obtain ⟨v,hv⟩ := act.defined ra k.ok
  let b : N M := ⟨v,(act.types hv).2.2⟩
  have avail : ¬ TargetUsed w (cp r b) := by
    rintro ⟨p,pb⟩
    have a : lo p = r := (same p _ pb).trans (lo_cp _ _)
    have read := previous p (cp r b) pb _ ra (a.symm ▸ ar)
    rw [hi_cp] at read
    have e : hi p = k := N.ext (act.distinct read hv)
    have eq : p = cp r k := (IU4101DenseMixed.pair_split p).symm.trans
      (by rw [a,e])
    exact freshFrom ⟨_,eq ▸ pb⟩
  have pp : initial (slotWord W (rank P.I r) b) d = initial (slotWord W (rank P.I r) l) d := by
    rcases parentReady with zr|⟨i,p,q,ip,iq,read⟩
    · subst d
      exact root_common_prefix trees ua di b l
    · exact common_parent_prefix trees ua di ((act.parent _ _ _ _ _ _ hv read).mp ip) iq
  let p := initial (slotWord W (rank P.I r) l) d
  let x := asN M (read M (slotWord W (rank P.I r) b) d.v)
  let y := asN M (read M (slotWord W (rank P.I r) l) d.v)
  have ⟨_,xb⟩ := slot_in_prefix_fiber trees ua di b
  have ⟨gp,yl⟩ := slot_in_prefix_fiber trees ua di l
  rw [pp] at xb
  change slotNumber W (rank P.I r) p d x = b at xb
  change slotNumber W (rank P.I r) p d y = l at yl
  obtain ⟨F,hF,done⟩ := actual_sibling_extension trees ua ar di gp act previous closed x y
    (by rwa [xb]) (by rwa [xb]) (by rwa [yl])
  exact ⟨F,hF,by rwa [yl] at done⟩

end IU4101FiniteTreeExtension

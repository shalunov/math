import IU4102RestrictedFibre
import IU4102ProjectJoint
import IU4102ProjectOther
import IU4102PreparedSplitAligned
import IU4102MiddleRealization

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r : N M} {U U' Y Z b y w : M.obj}

theorem restricted_pair (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) :
    let H := shared (bookOf s h) d t k
    ProjectPair s i (Restricted s H d d k i) (Restricted s H t t k i) (Restricted s H d t k i)
      (Private (bookOf s h) d t k) (Private (bookOf s h) t d k)
      (LocalOnly s h d t k i) (LocalOnly s h t d k i) := by
  let g := bookOf s h
  have rev := swap_earlier s h e
  have right := restricted_classes s h act rev ia pr
  rw [shared_flip _ t d] at right
  have l := shared_left g d t k
  have r := shared_right g d t k
  refine ⟨restricted_classes s h act e ia pr,right,restricted_code s _ _ _ _ _,
    restricted_trans s h l,restricted_trans s h r,
    fun p q => restricted_trans s h r p (restricted_symm s q),
    fun p q => restricted_trans s h l (restricted_symm s p) q,
    restricted_common s h act e ia pr,?_,?_,restricted_other s h act e ia pr,?_⟩
  · exact fun no m => Classical.byContradiction fun absent => no ⟨m,absent⟩
  · intro no n
    have yes : ∃ m, Restricted s (shared g t d k) t d k i n m :=
      Classical.byContradiction fun absent => no ⟨n,absent⟩
    rw [shared_flip _ t d] at yes
    obtain ⟨m,p⟩ := yes
    exact ⟨m,restricted_symm s p⟩
  intro one m b
  obtain ⟨n,sib,bad,fresh⟩ := restricted_other s h act rev ia pr one m b
  rw [shared_flip _ t d] at bad fresh
  exact ⟨n,sib,fun ⟨j,p⟩ => bad ⟨j,restricted_symm s p⟩,fresh⟩

theorem AlignedSplit.reversed (a : AlignedSplit s h d t k U U' Y Z c c') :
    AlignedSplit s h t d k U' U Z Y c' c := by
  refine ⟨swap_earlier s h a.prior,a.right,a.left,
    fun i ik f => (a.below i ik f).symm,a.second,a.first,?_,?_⟩
  · rintro m n ⟨u,um,un⟩ x
    exact (a.data n m ⟨u,un,um⟩ x).symm
  intro n m y b ny mb
  exact ⟨fun ⟨u,uy,ub⟩ => swap_view _ ((a.exactView m n b y mb ny).mp ⟨u,ub,uy⟩),
    fun hit => by
      obtain ⟨u,ub,uy⟩ := (a.exactView m n b y mb ny).mpr (swap_view _ hit)
      exact ⟨u,uy,ub⟩⟩

theorem AlignedSplit.oldSlot (act : Actual s h D₀) (a : AlignedSplit s h d t k U U' Y Z c c')
    (wk : M.mem w k) (mb : IU4102.rel U w m.v b) (ny : IU4102.rel U' w n.v y)
    (hit : SameView (bookOf s h) d t w m n) : b = y := by
  obtain ⟨A,G,K,R,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,yj⟩ := IU4103.total diag.family ((diag.raw Y).mpr a.left.target)
  obtain ⟨J',zj⟩ := IU4103.total diag.family ((diag.raw Z).mpr a.right.target)
  have read : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K R s.C s.E s.Q s.P.X s.B Y Z J J' :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,yj,zj⟩
  let p : N M := ⟨b,(a.left.per.types mb).2.2⟩
  let q : N M := ⟨y,(a.right.per.types ny).2.2⟩
  have left := moved_value s a.left (k:=m) (l:=p) mb
  have right := moved_value s a.right (k:=n) (l:=q) ny
  have vals := (a.prior.old w wk m n).mp hit
  have same : SameNode s.E J J' w b y :=
    (node_value s (a.left.per.types mb).1 yj zj p q).mpr
      (left.symm.trans (vals.trans right))
  exact read.rigid s.P.H a.prior.here a.below (fun j jk =>
    moved_simple s h act a.prior.left a.left yj j (s.trees.height.1 _ a.prior.here _ jk)) wk same

theorem AlignedSplit.relatedParent (act : Actual s h D₀) (a : AlignedSplit s h d t k U U' Y Z c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (mb : IU4102.rel U i m.v b) (ny : IU4102.rel U' i n.v y)
    (hit : Restricted s (shared (bookOf s h) d t k) d t k i m n)
    {x : M.obj} (bx : PhysicalParent M.omega s.P.a s.L s.W i b w x) :
    PhysicalParent M.omega s.P.a s.L s.W i y w x := by
  obtain ⟨wi,xw,_⟩ := s.trees.parentType bx
  have wa := s.trees.height.1 _ ia _ wi
  obtain ⟨v,vx⟩ := a.left.per.ontoAt wa xw
  let l : N M := ⟨v,(a.left.per.types vx).2.1⟩
  have ml : PhysicalParent M.omega s.P.a s.L s.W i m.v w l.v :=
    (a.left.per.parent _ _ _ _ _ _ mb vx).mpr bx
  obtain ⟨r,nr⟩ := sibling_parent s ml n
  have wk := s.trees.gap s.P.H s.zero s.allocation pr ia ml
  have same := restricted_parent s h ia pr (shared_left _ _ _ _) (shared_right _ _ _ _)
    (visible_shared s h a.prior wk) hit ml nr
  obtain ⟨z,rz⟩ := a.right.per.defined wa r.ok
  have eq := a.oldSlot s h act wk vx rz same
  exact eq.symm ▸ (a.right.per.parent _ _ _ _ _ _ ny rz).mp nr

theorem AlignedSplit.restrictedSiblings (act : Actual s h D₀) (a : AlignedSplit s h d t k U U' Y Z c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (mb : IU4102.rel U i m.v b) (ny : IU4102.rel U' i n.v y)
    (hit : Restricted s (shared (bookOf s h) d t k) d t k i m n) :
    Siblings M.omega s.P.a s.L s.W i b y := by
  have rev := restricted_symm s hit
  rw [shared_flip _ d t] at rev
  exact fun _ _ => ⟨a.relatedParent s h act ia pr mb ny hit,
    (a.reversed s h).relatedParent s h act ia pr ny mb rev⟩

#print axioms restricted_pair
#print axioms AlignedSplit.reversed
#print axioms AlignedSplit.oldSlot
#print axioms AlignedSplit.relatedParent
#print axioms AlignedSplit.restrictedSiblings
end IU4102PreparedSplit

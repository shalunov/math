import IU4102PreparedSplitCarry
import IU4102PreparedSplitMotion

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t v U U' Y Z c c' : M.obj}

structure AlignedSplit (s : Setting M) (h : Batch M) (d t v U U' Y Z c c' : M.obj) : Prop where
  prior : Earlier s h d t v
  left : DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y
  right : DiagramMove M.omega s.P.a s.L s.W U' (prepared (bookOf s h) t) Z
  below : RawBelow Y Z v
  first : SharedLabels M.omega s.P.a s.L s.W v c (Private (bookOf s h) d t v)
  second : SharedLabels M.omega s.P.a s.L s.W v c' (Private (bookOf s h) t d v)
  data : SharedData Y Z v c c'
  exactView : ∀ (k l : N M) (m n : M.obj), IU4102.rel U v k.v m → IU4102.rel U' v l.v n →
    (SharedIndex c c' m n ↔ SameView (bookOf s h) d t v k l)

/-- Every pair of actions producing the same literal lower prefix admits
common labels on the actual slot sets, preserving both parent fibres. -/
theorem labels_for_moves (act : Actual s h D₀) (e : Earlier s h d t v)
    (one : DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y)
    (two : DiagramMove M.omega s.P.a s.L s.W U' (prepared (bookOf s h) t) Z)
    (pre : RawBelow Y Z v) : ∃ c c', AlignedSplit s h d t v U U' Y Z c c' := by
  obtain ⟨f,gf,fi,par,cover⟩ := common_indices s h act e
  obtain ⟨g,gg,gi,cover',pair⟩ := partner s h act e gf fi cover
  obtain ⟨c,lc,rd⟩ := carry_labels s h e.here (side s h act e) one.per one.per gf fi cover
    (fun a k b l ak ab kl => (one.per.siblingsIff s.P.H s.trees ab kl).mp (par a k ak))
  have parent (a l b n : M.obj) (al : IU4102.val g a l) (ab : IU4102.rel U v a b)
      (ln : IU4102.rel U' v l n) : Siblings M.omega s.P.a s.L s.W v b n := by
    obtain ⟨k,ak⟩ := IU4103.total gf (one.per.types ab).2.1
    obtain ⟨m,km⟩ := one.per.defined e.here (IU4103.typed gf ak).2
    let x : N M := ⟨k,(one.per.types km).2.1⟩
    let y : N M := ⟨l,(two.per.types ln).2.1⟩
    have bm := (one.per.siblingsIff s.P.H s.trees ab km).mp (par _ _ ak)
    exact bm.trans (moved_match s h act e one two pre km ln ((pair x y).mp ⟨a,ak,al⟩)).1
  obtain ⟨c',rc,rd'⟩ := carry_labels s h e.here (side s h act (swap_earlier s h e))
    one.per two.per gg gi cover' parent
  have exact' (k l : N M) (m n : M.obj) (km : IU4102.rel U v k.v m) (ln : IU4102.rel U' v l.v n) :
      SharedIndex c c' m n ↔ SameView (bookOf s h) d t v k l := by
    rw [← pair]
    constructor
    · rintro ⟨b,bm,bn⟩
      obtain ⟨a,ab⟩ := one.per.ontoAt e.here (IU4103.typed lc.labels bm).1
      exact ⟨a,(rd _ _ _ _ ab km).mp bm,(rd' _ _ _ _ ab ln).mp bn⟩
    rintro ⟨a,ak,al⟩
    obtain ⟨b,ab⟩ := one.per.defined e.here (IU4103.typed gf ak).1
    exact ⟨b,(rd _ _ _ _ ab km).mpr ak,(rd' _ _ _ _ ab ln).mpr al⟩
  refine ⟨c,c',e,one,two,pre,lc,rc,?_,exact'⟩
  intro m n sh
  obtain ⟨b,bm,bn⟩ := sh
  obtain ⟨k,km⟩ := one.per.ontoAt e.here (IU4103.typed lc.labels bm).2
  obtain ⟨l,ln⟩ := two.per.ontoAt e.here (IU4103.typed rc.labels bn).2
  let x : N M := ⟨k,(one.per.types km).2.1⟩
  let y : N M := ⟨l,(two.per.types ln).2.1⟩
  exact (moved_match s h act e one two pre km ln ((exact' x y m n km ln).mp ⟨b,bm,bn⟩)).2

/-- Exact physical test after the two moves. At an addressed rank
both the parent and the slot payload participate in the test. -/
theorem AlignedSplit.raw_iff (act : Actual s h D₀) (a : AlignedSplit s h d t v U U' Y Z c c')
    (m n : M.obj) :
    SharedIndex c c' m n ↔ Siblings M.omega s.P.a s.L s.W v m n ∧
      ∃ x, IU4102.rel Y v m x ∧ IU4102.rel Z v n x := by
  constructor
  · intro sh
    have hit := sh
    obtain ⟨_,bm,_⟩ := hit
    obtain ⟨x,mx⟩ := a.left.target.cellAt a.prior.here (IU4103.typed a.first.labels bm).2
    exact ⟨sh.sameParent a.first a.second,x,mx,(a.data m n sh x).mp mx⟩
  rintro ⟨sib,x,mx,nx⟩
  obtain ⟨A,G,K,R,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,yj⟩ := IU4103.total diag.family ((diag.raw Y).mpr a.left.target)
  obtain ⟨J',zj⟩ := IU4103.total diag.family ((diag.raw Z).mpr a.right.target)
  have r : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K R s.C s.E s.Q s.P.X s.B Y Z J J' :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,yj,zj⟩
  have mn := r.commonCell s.P.H a.prior.here a.below sib mx nx
  obtain ⟨_,mw,nw⟩ := r.extent mn
  obtain ⟨k,km⟩ := a.left.per.ontoAt a.prior.here mw
  obtain ⟨l,ln⟩ := a.right.per.ontoAt a.prior.here nw
  let u : N M := ⟨k,(a.left.per.types km).2.1⟩
  let w : N M := ⟨l,(a.right.per.types ln).2.1⟩
  have eq := (node_value s a.prior.here yj zj ⟨m,mw⟩ ⟨n,nw⟩).mp mn
  have left := moved_value s a.left (k:=u) (l:=⟨m,mw⟩) km
  have right := moved_value s a.right (k:=w) (l:=⟨n,nw⟩) ln
  exact (a.exactView u w m n km ln).mpr
    ((rank_agreement s h act a.prior.left a.prior.right a.prior.here a.prior.below u w).mpr
      (left.trans (eq.trans right.symm)))

theorem Pairing.align (act : Actual s h D₀) (pair : Pairing s h d t v c c') :
    ∃ U U' Y Z f g, AlignedSplit s h d t v U U' Y Z f g := by
  obtain ⟨U,U',Y,Z,one,two,pre⟩ := IU4102PreparedSplit.align s h act pair.prior
  exact ⟨U,U',Y,Z,labels_for_moves s h act pair.prior one two pre⟩

theorem least_aligned (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    {b : M.obj} (ba : IU4102.le b s.P.a) (diff : ¬ IU4102.meet s.J b d t) :
    ∃ v U U' Y Z c c', M.mem v b ∧ IU4102.meet s.J v d t ∧ ¬ IU4102.rel s.J v d t ∧
      AlignedSplit s h d t v U U' Y Z c c' ∧
      (Private (bookOf s h) d t v ∨ Private (bookOf s h) t d v) := by
  obtain ⟨v,_,_,vb,before,ne,pair,priv⟩ := least_pair s h act hd ht ba diff
  obtain ⟨U,U',Y,Z,c,c',a⟩ := pair.align s h act
  exact ⟨v,U,U',Y,Z,c,c',vb,before,ne,a,priv⟩

#print axioms labels_for_moves
#print axioms AlignedSplit.raw_iff
#print axioms Pairing.align
#print axioms least_aligned
end IU4102PreparedSplit

import IU4102PreparedSplitIndex
import IU4102NativePullLabels

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t v U T f : M.obj}

/-- Pair the left fibre enumeration with its unique right mate,
before transporting either diagram. -/
theorem partner (act : Actual s h D₀) (e : Earlier s h d t v)
    (gf : IU4103.maps f M.omega M.omega) (fi : IU4101.inj f)
    (cover : ∀ k : N M, (∃ z, IU4102.val f z k.v) ↔ Matched (bookOf s h) d t v k) :
    ∃ g, IU4103.maps g M.omega M.omega ∧ IU4101.inj g ∧
      (∀ l : N M, (∃ z, IU4102.val g z l.v) ↔ Matched (bookOf s h) t d v l) ∧
      ∀ k l : N M, SharedIndex f g k.v l.v ↔ SameView (bookOf s h) d t v k l := by
  let b := bookOf s h
  let next := mate b d t v
  obtain ⟨g,gg,rg⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (mate_code b d t v (Num.norm ((V.const f).rd (V.root M)))).v (fun _ _ => N.ok _)
  have spec (z : M.obj) (k l : N M) (zk : IU4102.val f z k.v) :
      IU4102.val g z l.v ↔ SameView b d t v k l := by
    have p := mate_read s h act e.right e.here ((cover k).mp ⟨z,zk⟩)
    rw [rg,read_old gf zk,asN_v,and_iff_right (show M.mem z M.omega from (IU4103.typed gf zk).1)]
    exact ⟨fun eq => (show l = next k from N.ext eq).symm ▸ p,fun q =>
      congrArg N.v (view_unique s h act e.right e.here q p)⟩
  have exact' (k l : N M) : SharedIndex f g k.v l.v ↔ SameView b d t v k l := by
    refine ⟨fun ⟨z,zk,zl⟩ => (spec z k l zk).mp zl,?_⟩
    intro sv
    obtain ⟨z,zk⟩ := (cover k).mpr ⟨l,sv⟩
    exact ⟨z,zk,(spec z k l zk).mpr sv⟩
  refine ⟨g,gg,?_,?_,exact'⟩
  · intro z y n zn yn
    obtain ⟨k,zk⟩ := IU4103.total gf (IU4103.typed gg zn).1
    obtain ⟨l,yl⟩ := IU4103.total gf (IU4103.typed gg yn).1
    let a : N M := ⟨k,(IU4103.typed gf zk).2⟩
    let c : N M := ⟨l,(IU4103.typed gf yl).2⟩
    let r : N M := ⟨n,(IU4103.typed gg zn).2⟩
    have kl : k = l := congrArg N.v (view_unique s h act e.left e.here
      (swap_view b ((spec z a r zk).mp zn)) (swap_view b ((spec y c r yl).mp yn)))
    exact fi z y l (kl ▸ zk) yl
  intro l
  constructor
  · rintro ⟨z,zl⟩
    obtain ⟨k,zk⟩ := IU4103.total gf (IU4103.typed gg zl).1
    let a : N M := ⟨k,(IU4103.typed gf zk).2⟩
    exact ⟨a,swap_view b ((spec z a l zk).mp zl)⟩
  rintro ⟨k,lk⟩
  obtain ⟨z,_,zl⟩ := (exact' k l).mpr (swap_view b lk)
  exact ⟨z,zl⟩

theorem carry_embedding (per : TreeAction M.omega s.P.a s.L s.W T)
    {m n : M.obj} (mn : IU4102.rel T v m n) {P Q : M.obj → Prop}
    (send : ∀ x y, IU4102.rel T v x y → P x → Q y)
    (emb : IU4102.emb (IU4102.el M.omega) (fun l =>
      InFibre M.omega s.P.a s.L s.W v m l ∧ P l)) :
    IU4102.emb (IU4102.el M.omega) (fun l => InFibre M.omega s.P.a s.L s.W v n l ∧ Q l) := by
  obtain ⟨j,gj,ij⟩ := emb
  have jw : IU4103.maps j M.omega M.omega :=
    IU4101.retype gj (fun _ _ p => (IU4103.typed gj p).2.1.1)
  obtain ⟨τ,hτ⟩ := IU4103.total per.family (per.types mn).1
  have gt := (IU4103.typed per.family hτ).2.1
  obtain ⟨r,gr,rd⟩ := payloadCompose s.P.H jw gt
  refine ⟨r,IU4101.retype gr ?_,?_⟩
  · intro b y by'
    obtain ⟨x,bx,xy⟩ := (rd b y).mp by'
    have px := (IU4103.typed gj bx).2
    have rel : IU4102.rel T v x y := ⟨τ,hτ,xy⟩
    exact ⟨⟨(per.types rel).2.2,(per.siblingsIff s.P.H s.trees mn rel).mp px.1.2⟩,
      send x y rel px.2⟩
  intro b c y by' cy
  obtain ⟨x,bx,xy⟩ := (rd _ _).mp by'
  obtain ⟨z,cz,zy⟩ := (rd _ _).mp cy
  exact ij b c z ((per.distinct ⟨τ,hτ,xy⟩ ⟨τ,hτ,zy⟩) ▸ bx) cz

/-- The same action on the shared index is used for both sides.
The output slot follows the action of its own side. -/
theorem carry_labels (va : M.mem v s.P.a) (data : Side s h d t v)
    (idx : TreeAction M.omega s.P.a s.L s.W U) (per : TreeAction M.omega s.P.a s.L s.W T)
    (gf : IU4103.maps f M.omega M.omega) (fi : IU4101.inj f)
    (cover : ∀ k : N M, (∃ z, IU4102.val f z k.v) ↔ Matched (bookOf s h) d t v k)
    (par : ∀ a k b l, IU4102.val f a k → IU4102.rel U v a b → IU4102.rel T v k l →
      Siblings M.omega s.P.a s.L s.W v b l) :
    ∃ c, SharedLabels M.omega s.P.a s.L s.W v c (Private (bookOf s h) d t v) ∧
      ∀ a k b l, IU4102.rel U v a b → IU4102.rel T v k l →
        (IU4102.val c b l ↔ IU4102.val f a k) := by
  obtain ⟨R,act,rev⟩ := idx.inverse s.P.H
  obtain ⟨r,vr⟩ := IU4103.total act.family va
  obtain ⟨u,vu⟩ := IU4103.total per.family va
  have gr := (IU4103.typed act.family vr).2.1
  have gu := (IU4103.typed per.family vu).2.1
  obtain ⟨g,gg,rg⟩ := payloadCompose s.P.H gr gf
  obtain ⟨c,gc,rc⟩ := payloadCompose s.P.H gg gu
  have read (b l : M.obj) : IU4102.val c b l ↔
      ∃ a k, IU4102.rel U v a b ∧ IU4102.val f a k ∧ IU4102.rel T v k l := by
    rw [rc]
    constructor
    · rintro ⟨k,bk,kl⟩
      obtain ⟨a,ba,ak⟩ := (rg _ _).mp bk
      exact ⟨a,k,(rev v b a).mp ⟨r,vr,ba⟩,ak,u,vu,kl⟩
    rintro ⟨a,k,ab,ak,kl⟩
    exact ⟨k,(rg _ _).mpr ⟨a,(act.readAt vr).mp ((rev v b a).mpr ab),ak⟩,
      (per.readAt vu).mp kl⟩
  have inc (k l : M.obj) (kl : IU4102.rel T v k l) :
      (∃ b, IU4102.val c b l) ↔ Matched (bookOf s h) d t v (asN M k) := by
    let x : N M := ⟨k,(per.types kl).2.1⟩
    rw [show asN M k = x from asN_v x,← cover]
    constructor
    · rintro ⟨b,bl⟩
      obtain ⟨a,m,_,am,ml⟩ := (read b l).mp bl
      exact ⟨a,show IU4102.val f a k from per.distinct ml kl ▸ am⟩
    rintro ⟨a,ak⟩
    obtain ⟨b,ab⟩ := idx.defined va (IU4103.typed gf ak).1
    exact ⟨b,(read _ _).mpr ⟨a,k,ab,ak,kl⟩⟩
  refine ⟨c,⟨gc,?_,?_,?_,?_,?_⟩,?_⟩
  · intro b y l bl yl
    obtain ⟨a,k,ab,ak,kl⟩ := (read _ _).mp bl
    obtain ⟨x,z,xy,xz,zl⟩ := (read _ _).mp yl
    cases per.distinct kl zl
    cases fi _ _ _ ak xz
    exact idx.single ab xy
  · intro b l bl
    obtain ⟨a,k,ab,ak,kl⟩ := (read _ _).mp bl
    exact par a k b l ak ab kl
  · intro n nw
    obtain ⟨m,mn⟩ := per.ontoAt va nw
    exact carry_embedding s per mn (fun x y xy => (inc x y xy).mpr)
      (data.common m (per.types mn).2.1)
  · intro no l lw
    obtain ⟨k,kl⟩ := per.ontoAt va lw
    exact (inc k l kl).mpr (data.limited no _)
  · intro priv n nw
    obtain ⟨m,mn⟩ := per.ontoAt va nw
    exact carry_embedding s per mn (fun x y xy => (not_congr (inc x y xy)).mpr)
      (data.other priv m (per.types mn).2.1)
  intro a k b l ab kl
  refine ⟨?_,fun ak => (read _ _).mpr ⟨a,k,ab,ak,kl⟩⟩
  intro bl
  obtain ⟨x,y,xb,xy,yl⟩ := (read _ _).mp bl
  cases idx.distinct ab xb
  cases per.distinct kl yl
  exact xy

#print axioms partner
#print axioms carry_embedding
#print axioms carry_labels
end IU4102PreparedSplit

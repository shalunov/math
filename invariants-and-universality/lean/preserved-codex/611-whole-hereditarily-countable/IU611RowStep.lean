import IU611Splice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Bind (M : Sets.{u}) (n r p q v : M.obj) :=
  ∀ h, M.mem h v ↔ ∃ f g, M.mem f p ∧ M.mem g q ∧ Cross M r f g ∧ Splice M n f g h

def Next (M : Sets.{u}) (n p q : M.obj) :=
  ∀ h, M.mem h q → ∃ f g, M.mem f p ∧ M.mem g p ∧ Splice M n f g h

def Crosses (M : Sets.{u}) (n q d : M.obj) :=
  ∀ i j, M.sub i n → M.sub j n → ∃ v, M.mem v d ∧
    ∀ f g x y, M.mem f q → M.mem g q → M.atPair f i x →
      M.atPair g (adjoin M n j) y → M.atPair v x y

theorem World.combine (k : World M c r a u s g b t) (hn : M.mem n M.omega)
    (od : OD M u u r) (hp : Stage M r a u n p) (hq : Stage M r a u n q)
    (link : RowLink M r p q) :
    ∃ v, Bind M n r p q v ∧ Stage M r a u (M.succ n) v := by
  obtain ⟨w,e⟩ := powerMaps (M.power (M.succ n)) a
  obtain ⟨v,h⟩ := separate w (P:=fun h => ∃ f g, M.mem f p ∧ M.mem g q ∧
    Cross M r f g ∧ Splice M n f g h) (by unfold Cross Splice RowRead Adds;repeat' foStep)
  have l : Bind M n r p q v := fun i => (h _).trans (and_iff_right_of_imp
    fun ⟨_,_,x,y,c,m⟩ => (e _).mpr (spliceRow (hp.2.2 _ x) (hq.2.2 _ y) c k.eqv k.inside m).1)
  refine ⟨_,l,?_,?_,?_⟩
  · obtain ⟨_,_,p,q,c⟩ := link
    obtain ⟨_,_,m⟩ := spliceExists (hp.2.2 _ p) (hq.2.2 _ q)
    exact fun t => z.empty_spec _ (t ▸ (l _).mpr ⟨_,_,p,q,c,m⟩)
  · apply odFromThree (orderedOD hp.2.1 hq.2.1) (ordinalOD u u (natOrdinal hn)) od
      (P:=fun x n r v => ∃ p q, x = M.ordered p q ∧ Bind M n r p q v)
    · intro α E X N R V hx hn hr hv;unfold Bind Cross Splice RowRead Adds;repeat' pureStep
    intro w
    refine ⟨?_,fun e => ⟨_,_,rfl,e.symm ▸ l⟩⟩
    rintro ⟨_,_,z',g⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp z'
    exact z.ext _ _ (fun i => (g i).trans (l i).symm)
  intro i hi
  obtain ⟨_,_,x,y,c,m⟩ := (l _).mp hi
  exact spliceRow (hp.2.2 _ x) (hq.2.2 _ y) c k.eqv k.inside m

theorem Splice.left (m : Splice M n f g h)
    (hi : M.sub i n) (e : M.atPair h i x) : M.atPair f i x := by
  rcases m.read.mp e with k|⟨_,k,q⟩
  · exact k
  exact False.elim (bitBefore hi ((q _).mpr (.inr rfl)))

theorem Splice.right (u : Row M r a n f) (v : Row M r a n g) (m : Splice M n f g h)
    (hi : M.sub i n) (e : M.atPair h (adjoin M n i) x) : M.atPair g i x := by
  rcases m.read.mp e with k|⟨_,k,q⟩
  · exact False.elim (bitBefore (u.index k) (adjoinH.mpr (.inr rfl)))
  obtain rfl := cancelAdd hi (v.index k) (addsIff.mp q)
  exact k

theorem World.next (k : World M c r a u s g b t) (hn : M.mem n M.omega) (od : OD M u u r)
    (dense : Dense M g d) (joint : Dense M t e) (hp : Stage M r a u n p) :
    ∃ q, Stage M r a u (M.succ n) q ∧ Next M n p q ∧ Crosses M n q d ∧
      JointHit M (M.succ n) q e := by
  obtain ⟨u,v,m,l,i,j,link,cross⟩ := k.fork hn dense hp
  obtain ⟨w,r,h⟩ := k.combine hn od m l link
  obtain ⟨q,qh,s,hit⟩ := k.makeJoint (z.infinity.1.2 _ hn) joint h
  refine ⟨_,qh,?_,?_,hit⟩
  · intro f hf
    obtain ⟨_,_,a,b,_,z⟩ := (r _).mp (s _ hf)
    exact ⟨_,_,i _ a,j _ b,z⟩
  intro x y hx hy
  obtain ⟨_,t,k⟩ := cross _ _ hx hy
  refine ⟨_,t,?_⟩
  intro f g i j hf hg e v
  obtain ⟨_,_,a,b,_,n⟩ := (r _).mp (s _ hf)
  obtain ⟨_,_,c,d,_,z⟩ := (r _).mp (s _ hg)
  exact k _ _ _ _ a d (n.left hx e) (z.right (m.2.2 _ c) (l.2.2 _ d) hy v)

end IU611.Fusion

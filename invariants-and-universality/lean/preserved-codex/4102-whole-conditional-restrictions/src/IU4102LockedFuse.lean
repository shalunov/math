import IU4102LockedLimit
import IU4102FixedJointFuse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

/-- Every requested finite window extends to serve the next original
test. Only the rows below j on the transported middle need be retained. -/
def LockedStep (w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ S U Y s A B d n, MarkBank w a L W S →
    JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U →
    DiagramMove w a L W U D₂ Y → val V₀ s A → val V₁ s B →
    RawBelow D₀ A l → RawBelow Y B j → d ∈ w → n ∈ w →
    ∃ T R Z r A' B' b, Grows w a L W S U T R ∧
      JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ R ∧
      DiagramMove w a L W R D₂ Z ∧ val V₀ r A' ∧ val V₁ r B' ∧
      RawBelow D₀ A' l ∧ RawBelow Z B' j ∧ SameWord s r d ∧ Served w D n r b

theorem LockedSpace.dense (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (graphs : RawChart w X V₀ V₁) (raw : RawAddressData w a D₂)
    (read : ∀ R, val Q U₀ R ↔ JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ R)
    (spec : LockedSpace w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q P)
    (pull : ∀ n r, n ∈ w → maps r w w → (row F n r ↔ ∃ s, val u r s ∧ row D n s))
    (step : LockedStep w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂) :
    DenseAt w P F := by
  intro x d n xp dw nw
  obtain ⟨_,s,t,y,b,A,B,Y,U,xs,xt,ty,tb,sa,sb,yy,lo,mid,act,mv,q⟩ := (spec _).mp xp
  have joint := (read _).mp q
  have move := mv.targetRaw H trees joint.right raw
  obtain ⟨S,bank',hold,rec⟩ := move.lockAll H trees num bank dw
  obtain ⟨T,R,Z,r,A',B',b',gr,more,new',ra,rb,lo',mid',sr,hit⟩ :=
    step _ _ _ _ _ _ _ _ bank' joint move sa sb lo mid dw nw
  obtain ⟨y',yz,word⟩ := (chart.openCylinder H trees.nats num bank yy
    ((chart.space _).mpr new'.target) d).mp (rec.near H move new' gr.2.2.2)
  obtain ⟨c,gc,act'⟩ := more.right.pack H num bank prod
  obtain ⟨t',ty',tc⟩ := prod.pair _ _ (typed chart.fn yz).1 gc
  obtain ⟨x',xr,xt'⟩ := prod.pair _ _ (typed graphs.1 ra).1 (typed prod.fst ty').1
  have bc := act.stable H trees.nats prod act' dw gr hold
  have tt := (prod.prefixEq _ _ _ _ _ _ _ ty tb ty' tc dw).mpr ⟨word,bc⟩
  exact ⟨x',b',(spec _).mpr ⟨(typed prod.fst xr).1,r,t',y',c,A',B',Z,R,
      xr,xt',ty',tc,ra,rb,yz,lo',mid',act',new'.acts,(read _).mpr more⟩,
    (prod.prefixEq _ _ _ _ _ _ _ xs xt xr xt' dw).mpr ⟨sr,tt⟩,
    hit.project prod pull xr nw⟩

theorem LockedStep.fuse (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ad : AD w) (dx : D₀ ∈ X) (mx : D₂ ∈ X)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (per : TreeAction w a L W U₀) (fixed : Stationary U₀)
    (step : LockedStep w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂) :
    TwoMeetsBelow w a L W l j V₀ V₁ D D₀ D₂ := by
  obtain ⟨Q,_,read⟩ := jointSpace H w a L W k i j c₃ c₀ h p₀ h h e₂ e₀
  obtain ⟨P,spec⟩ := lockedSpace H w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q
  obtain ⟨F,pull⟩ := pullComponents H w u D
  have raw := (chart.space _).mp mx
  have dense := spec.dense H trees num bank chart prod full.graphs raw (read U₀) pull step
  have live : ∃ x, x ∈ P := by
    have joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U₀ :=
      ⟨per,per,fun _ _ _ _ => Iff.rfl,fixed.respects _ _,fixed.respects _ _,fixed.respects _ _,
        fixed.respects _ _,fixed.respects _ _,fixed.respects _ _,fixed.respects _ _,
        fixed.respects _ _,fixed.respects _ _,fixed.respects _ _⟩
    obtain ⟨s,sa,sb⟩ := (full.exactRange _ _).mpr ⟨dx,mx,seed⟩
    obtain ⟨y,yy⟩ := chart.onto H trees.nats num bank _ mx
    obtain ⟨b,gb,act⟩ := per.pack H num bank prod
    obtain ⟨t,ty,tb⟩ := prod.pair _ _ (typed chart.fn yy).1 gb
    obtain ⟨x,xs,xt⟩ := prod.pair _ _ (typed full.graphs.1 sa).1 (typed prod.fst ty).1
    exact ⟨x,(spec _).mpr ⟨(typed prod.fst xs).1,s,t,y,b,D₀,D₂,D₂,U₀,xs,xt,ty,tb,sa,sb,yy,
      fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,act,
      (identityActualDiagram H trees per fixed raw).acts,(read _ _).mpr joint⟩⟩
  obtain ⟨x,gx,pass,lim⟩ := dense.branch H trees.nats ad (fun y h => ((spec _).mp h).1) live
  obtain ⟨s,xs⟩ := total prod.fst gx
  refine spec.limit H trees num bank chart prod full dx mx (fun _ q => ((read _ _).mp q).right)
    xs ?_ lim
  intro n nw
  obtain ⟨s',xs',hit⟩ := (pull _ _ nw gx).mp (pass _ nw)
  exact unique prod.fst xs' xs ▸ hit

#print axioms LockedSpace.dense
#print axioms LockedStep.fuse
end IU4102.Native

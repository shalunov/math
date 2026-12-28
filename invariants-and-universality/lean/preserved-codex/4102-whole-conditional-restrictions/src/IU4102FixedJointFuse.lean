import IU4102FixedRows
import IU4102NativeRelativeFuse
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X p I z o N e k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₁
  D u v P P' Q A p₄ p₅ : V}

/-- Restrict the joint code space by the fixed-prefix condition before
taking the dense branch. The finite extensions preserve both constraints. -/
theorem FixedWindow.denseJoint (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (pair' : RawChart w X p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (subspec : JointSpaceCode w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P P')
    (relative : FixedWindow w N u v k P' Q)
    (pull : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s))
    (finite : FixedJointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D D₀ D₁) : DenseAt w Q A := by
  intro r d n rq₀ dw nw
  obtain ⟨rp,guard⟩ := (relative _).mp rq₀
  obtain ⟨⟨_,s,t,b,c,Y,Z,rs,rt,tb,tc,sy,sz,⟨U₀,per₀,left,acts₀⟩,⟨U₁,per₁,right',acts₁⟩⟩,_⟩ :=
    (spec _).mp (((subspec _).mp rp).1)
  have joint := subspec.extract H num bank prod rp rt tb tc per₀ per₁ left right'
  have mv₀ : DiagramMove w a L W U₀ D₀ Y :=
    ⟨per₀,raw₀,(chart.space _).mp (typed pair'.1 sy).2,acts₀⟩
  have mv₁ : DiagramMove w a L W U₁ D₁ Z :=
    ⟨per₁,raw₁,(chart.space _).mp (typed pair'.2 sz).2,acts₁⟩
  obtain ⟨S₀,m₀,lock₀,rec₀⟩ := mv₀.lockAll H trees num bank dw
  obtain ⟨S₁,m₁,lock₁,rec₁⟩ := mv₁.lockAll H trees num bank dw
  have win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y Z s d :=
    ⟨sy,sz,mv₀,mv₁,joint.prefixBank,m₀.1,m₁.1,dw,rec₀,rec₁⟩
  obtain ⟨t₀,b₀,c₀',U',R',rt₀,tb₀,tc₀,_,rr,_,rf⟩ := guard
  cases unique prod.snd rt rt₀
  cases unique prod.fst tb tb₀
  cases unique prod.snd tc tc₀
  have fix := right'.fixesFrom num bank prod per₁ rr rf
  obtain ⟨_,_,U₂,U₃,_,_,q,h,gr₀,gr₁,act,f₁,out,gq,sq,hit⟩ :=
    finite _ _ _ _ _ _ _ _ win joint fix m₀ m₁ n nw
  obtain ⟨r',t',b',c',rp',rq,rt',tb',tc',left',right''⟩ := spec.pack num bank H prod out gq
  have bb := left.stable H trees.nats prod left' dw gr₀ lock₀
  have cc := right'.stable H trees.nats prod right'' dw gr₁ lock₁
  have tt := (prod.prefixEq _ _ _ _ _ _ _ tb tc tb' tc' dw).mpr ⟨bb,cc⟩
  have f₀ : FixesBelow U₂ k := fun i m n ik mn => f₁ i m n ik ((act.prefixBank i ik m n).mp mn)
  have member := (subspec r').mpr ⟨rp',t',b',c',U₂,U₃,rt',tb',tc',left',right'',act⟩
  exact ⟨r',h,(relative r').mpr ⟨member,t',b',c',U₂,U₃,rt',tb',tc',left',right'',f₀,f₁⟩,
    (prod.prefixEq _ _ _ _ _ _ _ rs rt rq rt' dw).mpr ⟨sq,tt⟩,hit.project prod pull rq nw⟩

theorem FixedJointService.fuse (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ad : AD w) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁)
    (ch : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (finite : FixedJointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁) :
    MeetsByIndex w a L W V₀ V₁ D D₀ D₁ := by
  have hw := trees.nats
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k V₀ V₁ D₀ D₁
  obtain ⟨P',subspec⟩ := jointSpaceCode H w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P
  obtain ⟨A,pull⟩ := pullComponents H w u D
  obtain ⟨Q,relative⟩ := fixedWindow H w N u v k P'
  have dense := relative.denseJoint H trees num bank chart prod ch.graphs raw₀ raw₁ spec subspec pull finite
  have nonempty : ∃ x, x ∈ Q := by
    obtain ⟨d,dw,empty⟩ := hw.1.1
    obtain ⟨U,act,eq⟩ := identityAction H w a L W
    have same (b : V) (p : V → V → Prop) : Respects b U U p := by
      intro m n r b' mn rb
      rw [eq b m n mn,eq b r b' rb]
    have joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U U :=
      ⟨act,act,fun _ _ _ _ => Iff.rfl,same _ _,same _ _,same _ _,same _ _,same _ _,
        same _ _,same _ _,same _ _,same _ _,same _ _⟩
    have fixed : FixesBelow U k := fun i m n _ => eq i m n
    have cl : ParentsClosed w a L W d := by
      rintro i m _ _ ⟨_,⟨t,td,_⟩,_⟩
      exact (empty t td).elim
    obtain ⟨s,sd,st⟩ := (ch.exactRange D₀ D₁).mpr
      ⟨(chart.space _).mpr raw₀,(chart.space _).mpr raw₁,seed⟩
    have win : PairWindow w a L W I z o N k V₀ V₁ D₀ D₁ d d U U D₀ D₁ s d :=
      ⟨sd,st,identityActualDiagram H trees act eq raw₀,identityActualDiagram H trees act eq raw₁,
        joint.prefixBank,cl,cl,dw,fun l _ _ _ ld => (empty _ ld).elim,
        fun l _ _ _ ld => (empty _ ld).elim⟩
    obtain ⟨x,t,b,c,xp,_,xt,tb,tc,left,right'⟩ :=
      spec.pack num bank H prod win (typed ch.graphs.1 sd).1
    have xp' := (subspec x).mpr ⟨xp,t,b,c,U,U,xt,tb,tc,left,right',joint⟩
    exact ⟨x,(relative x).mpr ⟨xp',t,b,c,U,U,xt,tb,tc,left,right',fixed,fixed⟩⟩
  have small : sub Q P := fun _ h => ((subspec _).mp ((relative _).mp h).1).1
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H hw ad
    (fun y h => ((spec _).mp (small y h)).1.1) nonempty
  obtain ⟨s,rs⟩ := total prod.fst gr
  have gs := (typed prod.fst rs).2
  obtain ⟨Y,sy⟩ := total ch.graphs.1 gs
  obtain ⟨Z,sz⟩ := total ch.graphs.2 gs
  have realized := spec.continuousLimit H trees num bank chart prod ch.graphs ch.continuous raw₀ raw₁
    rs sy sz (by
      intro d dw
      obtain ⟨x,h,eq⟩ := limit d dw
      exact ⟨x,small x h,eq⟩)
  refine ⟨s,Y,Z,gs,?_,sy,sz,realized⟩
  intro n nw
  obtain ⟨s',rs',hit⟩ := (pull _ _ nw gr).mp (pass _ nw)
  exact unique prod.fst rs' rs ▸ hit

#print axioms FixedWindow.denseJoint
#print axioms FixedJointService.fuse
end IU4102.Native

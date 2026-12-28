import IU4102FiniteOrbit
import IU4102CleanTransport

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}
open IU4103 IU4103.Form IU4101
variable {L W u v D D₀ D₁ P A₀ P' G : M.obj}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- Actual density in joint codes. A prefix of the branch only sees
finitely many slot addresses in the two actions and their inverses. -/
theorem FiniteOrbit.dense (H : ZF M.obj) (trees : AddressTrees M.omega a L W)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega a I z o e N₀)
    (chart : PhysicalChart M.omega a I z o N₀ X p) (prod : StreamProduct M.omega u v)
    (ka : M.mem k a) (ki : succ k i) (ij : succ i j) (zz : void z₀) (za : M.mem z₀ a)
    (left : PairSide M.omega a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide M.omega a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (raw₀ : RawAddressData M.omega a D₀) (raw₁ : RawAddressData M.omega a D₁)
    (seed : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    (full : OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (clean : CleanPair z₀ k c₀ c₁ G D₀ D₁) (pins : PinnedBottom z₀ k c₀ c₁ G V₀ V₁ D)
    (tests : RealTests M.omega D)
    (fit : FiniteOrbit M.omega a L W I z o N₀ z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    (spec : CodedWindow M.omega a L W N₀ u v k V₀ V₁ D₀ D₁ P)
    (subspec : JointSpaceCode M.omega N₀ u v k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ a L W P P')
    (pull : ∀ n r, M.mem n M.omega → maps r M.omega M.omega →
      (row A₀ n r ↔ ∃ s, val u r s ∧ row D n s)) : DenseAt M.omega P' A₀ := by
  intro r d n rp dw nw
  obtain ⟨⟨_,s,t,b,c,Y,Z,rs,rt,tb,tc,sy,sz,⟨U₀,per₀,one,acts₀⟩,⟨U₁,per₁,two,acts₁⟩⟩,_⟩ :=
    (spec _).mp (((subspec _).mp rp).1)
  have joint := subspec.extract H num bank prod rp rt tb tc per₀ per₁ one two
  have mv₀ : DiagramMove M.omega a L W U₀ D₀ Y :=
    ⟨per₀,raw₀,(chart.space _).mp (typed full.graphs.1 sy).2,acts₀⟩
  have mv₁ : DiagramMove M.omega a L W U₁ D₁ Z :=
    ⟨per₁,raw₁,(chart.space _).mp (typed full.graphs.2 sz).2,acts₁⟩
  have current := clean.joint H trees.height ka zz za joint mv₀ mv₁
  obtain ⟨l,lw,service⟩ := fit _ _ _ _ d mv₀ mv₁ joint dw
  obtain ⟨h,hw,dh,lh⟩ := jointLength H trees.nats dw lw
  obtain ⟨r',Y',Z',sr,⟨A,na,ra⟩,ry,rz,pin₀,pin₁⟩ := pins _ _ _ sy sz current h l n hw lw nw
  obtain ⟨yx,zx,typed'⟩ := (full.exactRange Y' Z').mp ⟨r',ry,rz⟩
  obtain ⟨near₀,near₁⟩ := full.keep _ _ _ _ _ _ _ sy sz ry rz lw (sr.cut lh)
  obtain ⟨m,mw,stay⟩ := (typed tests na).2.2.1 r' ra
  obtain ⟨f,fw,df,mf⟩ := jointLength H trees.nats dw mw
  obtain ⟨U₂,U₃,Y₂,Y₃,banks,keep₀,keep₁,mv₂,mv₃,ny,nz⟩ :=
    service _ _ ((chart.space _).mp yx) ((chart.space _).mp zx) typed' near₀ near₁
      (fun m x mb => (pin₀ m x mb).symm) (fun m x mb => (pin₁ m x mb).symm) f fw
  have pair' := banks.transport H trees ka ki ij left right mv₂ mv₃ seed
  obtain ⟨q,gq,rq,qy,qz⟩ := full.reopen _ _ _ _ _ _ ry rz
    ((chart.space _).mpr mv₂.target) ((chart.space _).mpr mv₃.target) pair' fw ny nz
  obtain ⟨r₂,t',b',c',rp',rq',rt',tb',tc',l',r''⟩ :=
    subspec.packMoves H num bank prod spec mv₂ mv₃ banks gq qy qz
  have bb := one.sameDigits H trees.nats prod l' dw keep₀
  have cc := two.sameDigits H trees.nats prod r'' dw keep₁
  have tt := (prod.prefixEq _ _ _ _ _ _ _ tb tc tb' tc' dw).mpr ⟨bb,cc⟩
  have hit : Served M.omega D n q f :=
    ⟨fw,fun v gv qv => ⟨A,na,stay v gv ((rq.trans qv).cut mf)⟩⟩
  exact ⟨r₂,f,rp',(prod.prefixEq _ _ _ _ _ _ _ rs rt rq' rt' dw).mpr
    ⟨(sr.cut dh).trans (rq.cut df),tt⟩,hit.project prod pull rq' nw⟩

#print axioms FiniteOrbit.dense
end IU4102.Native

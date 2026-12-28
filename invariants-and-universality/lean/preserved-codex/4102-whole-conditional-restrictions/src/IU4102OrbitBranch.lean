import IU4102OrbitFuse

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

theorem FiniteOrbit.fuse (H : ZF M.obj) (trees : AddressTrees M.omega a L W)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega a I z o e N₀)
    (chart : PhysicalChart M.omega a I z o N₀ X p) (prod : StreamProduct M.omega u v)
    (ad : AD M.omega) (ka : M.mem k a) (ki : succ k i) (ij : succ i j) (zz : void z₀) (za : M.mem z₀ a)
    (left : PairSide M.omega a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide M.omega a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (raw₀ : RawAddressData M.omega a D₀) (raw₁ : RawAddressData M.omega a D₁)
    (seed : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    (full : OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (clean : CleanPair z₀ k c₀ c₁ G D₀ D₁) (pins : PinnedBottom z₀ k c₀ c₁ G V₀ V₁ D)
    (tests : RealTests M.omega D)
    (fit : FiniteOrbit M.omega a L W I z o N₀ z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    : MeetsByIndex M.omega a L W V₀ V₁ D D₀ D₁ := by
  have hw := trees.nats
  obtain ⟨P,spec⟩ := codedWindow H M.omega a L W N₀ u v k V₀ V₁ D₀ D₁
  obtain ⟨P',subspec⟩ := jointSpaceCode H M.omega N₀ u v k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ a L W P
  obtain ⟨A,pull⟩ := pullComponents H M.omega u D
  have dense := fit.dense H trees num bank chart prod ka ki ij zz za left right raw₀ raw₁ seed
    full clean pins tests spec subspec pull
  obtain ⟨U,act,id'⟩ := identityAction H M.omega a L W
  have same := Stationary.respects (U₀ := U) id'
  have joint : JointBanks M.omega a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U U :=
    ⟨act,act,fun _ _ _ _ => Iff.rfl,same _ _,same _ _,same _ _,same _ _,same _ _,
      same _ _,same _ _,same _ _,same _ _,same _ _⟩
  obtain ⟨s,sd,st⟩ := (full.exactRange D₀ D₁).mpr
    ⟨(chart.space _).mpr raw₀,(chart.space _).mpr raw₁,seed⟩
  obtain ⟨x,_,_,_,xp,_⟩ := subspec.packMoves H num bank prod spec
    (identityActualDiagram H trees act id' raw₀) (identityActualDiagram H trees act id' raw₁)
    joint (typed full.graphs.1 sd).1 sd st
  have small : sub P' P := fun _ h => ((subspec _).mp h).1
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H hw ad
    (fun y h => ((spec _).mp (small y h)).1.1) ⟨x,xp⟩
  obtain ⟨q,rq⟩ := total prod.fst gr
  have gq := (typed prod.fst rq).2
  obtain ⟨Y,qy⟩ := total full.graphs.1 gq
  obtain ⟨Z,qz⟩ := total full.graphs.2 gq
  refine ⟨q,Y,Z,gq,?_,qy,qz,spec.continuousLimit H trees num bank chart prod full.graphs
    full.continuous raw₀ raw₁ rq qy qz ?_⟩
  · intro n nw
    obtain ⟨s',rs',hit⟩ := (pull _ _ nw gr).mp (pass _ nw)
    exact unique prod.fst rs' rq ▸ hit
  intro d dw
  obtain ⟨x,h,eq⟩ := limit d dw
  exact ⟨x,small x h,eq⟩

#print axioms FiniteOrbit.fuse
end IU4102.Native

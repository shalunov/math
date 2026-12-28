import IU4102Bookings

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {R T a b : M.obj} {n₀ n₁ : N M}
variable (F : Layout s) (g : Start s)

def Layout.turn : Layout s :=
  ⟨F.k,F.i,F.j,F.c₁,F.c₀,F.p₁,F.p₀,F.q₁,F.q₀,F.e₁,F.e₀,F.priv₁,F.priv₀,F.local₁,
    F.local₀,F.ka,F.ki,F.ij,F.right,F.left⟩

theorem sharedTurn (h : SharedIndex c₀ c₁ a b) : SharedIndex c₁ c₀ b a := by
  obtain ⟨m,u,v⟩ := h
  exact ⟨m,v,u⟩

theorem memberTurn (h : MemberPair p₀ p₁ q₀ q₁ a b) : MemberPair p₁ p₀ q₁ q₀ b a := by
  obtain ⟨m,n,u,v,x⟩ := h
  exact ⟨n,m,v,u,sharedTurn x⟩

theorem Layout.turnActions (h : F.Actions R T) : F.turn.Actions T R := by
  refine ⟨h.right,h.left,fun i ik m n => (h.prefixBank _ ik m n).symm,?_,h.common₁,h.common₀,
    h.group₁,h.group₀,?_,h.members₁,h.members₀,h.extra₁,h.extra₀⟩
  · intro _ _ _ _ x y
    exact ⟨fun z => sharedTurn ((h.common _ _ _ _ y x).mp (sharedTurn z)),
      fun z => sharedTurn ((h.common _ _ _ _ y x).mpr (sharedTurn z))⟩
  intro _ _ _ _ x y
  exact ⟨fun z => memberTurn ((h.members _ _ _ _ y x).mp (memberTurn z)),
    fun z => memberTurn ((h.members _ _ _ _ y x).mpr (memberTurn z))⟩

theorem Layout.turnTyped (h : F.Typed Y Z) : F.turn.Typed Z Y := by
  obtain ⟨old,sh,one,two,x,a,b⟩ := h
  exact ⟨fun i ik f => (old i ik f).symm,fun m n mn u => (sh _ _ (sharedTurn mn) u).symm,
    two,one,fun m n l r mn lr => (x n m r l (memberTurn mn) (sharedTurn lr)).symm,b,a⟩

def Start.turn : Start s :=
  ⟨g.layout.turn,g.D₁,g.D₀,g.A₁,g.A₀,g.Y₁,g.Y₀,g.right,g.left,g.layout.turnTyped g.typed⟩

theorem Start.turnPaired (p : g.Paired R T) : g.turn.Paired T R := by
  obtain ⟨r,t,u,v,h,x,y⟩ := p
  exact ⟨t,r,v,u,g.layout.turnActions h,y,x⟩

theorem Layout.turnBooked (h : F.Booked w v) : F.turn.Booked v w :=
  ⟨fun _ k => (h.below _ k).symm,fun _ _ u => (h.shared _ _ (sharedTurn u)).symm,
    fun ia _ _ u => (h.classes ia _ _ (sharedTurn u)).symm⟩

theorem Start.turnReady (h : g.Ready Y Z n₀ n₁ w v) : g.turn.Ready Z Y n₁ n₀ v w := by
  obtain ⟨R,T,p,a,b⟩ := h.done
  exact ⟨h.right,h.left,g.layout.turnBooked h.booked,T,R,g.turnPaired p,b,a⟩

#print axioms Start.turnReady
end IU4102Physical

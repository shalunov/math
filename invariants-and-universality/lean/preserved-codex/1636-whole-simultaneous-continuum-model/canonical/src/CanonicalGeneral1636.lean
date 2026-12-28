import CanonicalAction1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Canonical
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}

theorem mixed (u : Accepts V.toSets Y₀ T₁)
    (s : ∀ X M, Axes V.toSets N X M →
      ∀ f, Separate V.toSets N X M Y₀ T₁ f → Matches V.toSets N X M Y F w (V.app f)) :
    Mixed V.toSets N Y F Y₀ T₁ w := by
  intro X M a
  refine ⟨s X M a,?_⟩
  rintro U L o J f b c ⟨B,t,m,e⟩
  obtain ⟨q,d⟩ := u _ _ _ _ b c
  have i : Into V.toSets U L Y₀ T₁ q := d
  obtain ⟨g,k,v⟩ := into_compose m i
  have z : Separate V.toSets N X M Y₀ T₁ g := by
    refine ⟨B,t,k,?_⟩
    intro j l x y z h r p w
    rw [v _ p,v _ h,v _ r,e _ l x y z h r p w,i.2.2 _ _ (m.2 _ h).1 (m.2 _ r).1]
  obtain ⟨A,h,l,j,r⟩ := s X M a g z
  refine ⟨q,i,A,h,l,j,?_⟩
  intro x p
  obtain ⟨y,n,b,e⟩ := r x p
  exact ⟨y,n,b,e.trans (v x ((t _).mpr p))⟩

theorem skew (u : Accepts V.toSets Y₀ T₁) (d : Conjugation.GroupOn V.toSets Y₀ T₁ p J)
    (s : ∀ X M o I, AbelianOn V.toSets X M o I → V.AtMost X (V.power V.omega) →
      ∀ f, Shared V.toSets N X M Y₀ T₁ f → Vanishes V.toSets N X p f →
      Common V.toSets N X M Y F w (V.app f)) :
    Skew V.toSets N Y F Y₀ T₁ p w := by
  intro X M o I a r
  refine ⟨s X M o I a r,?_⟩
  rintro U L j K f b c ⟨B,t,m,e⟩ v
  obtain ⟨q,⟨q₁,q₂,q₃⟩,l⟩ := (Conjugation.embedding_iff (Conjugation.group b.1)
    (Conjugation.group d)).mp (u _ _ _ _ b c)
  have i : Into V.toSets U L Y₀ T₁ q := ⟨q₁,l,q₃⟩
  obtain ⟨g,k,y⟩ := into_compose m i
  have z : Shared V.toSets N X M Y₀ T₁ g := by
    refine ⟨B,t,k,?_⟩
    intro j l x y' z h r p w
    rw [y _ p,y _ h,y _ r,e _ l x y' z h r p w,i.2.2 _ _ (m.2 _ h).1 (m.2 _ r).1]
  have b : Vanishes V.toSets N X p g := by
    intro x a i j h l u
    exact (y x ((t _).mpr a)).trans ((congrArg (V.app q) (v x a i j h l u)).trans q₂)
  obtain ⟨h,e,k⟩ := s X M o I a r g z b
  refine ⟨q,i,h,e,?_⟩
  intro x p
  obtain ⟨z,n,b,e⟩ := k x p
  exact ⟨z,n,b,e.trans (y x ((t _).mpr p))⟩

end Canonical
end Interval
end IU1636.Relative

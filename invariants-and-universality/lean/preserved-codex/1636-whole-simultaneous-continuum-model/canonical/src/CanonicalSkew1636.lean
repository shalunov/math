import CanonicalGuest1636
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
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

theorem skew_host (c : V.Equinum (V.power V.omega) V.omegaTwo) (J₂ : Engine O)
    (A₂ : Cube J₂.C.H V.omega) {P : Cube O.group V.omega} (W : Signs.Operator A₂ P)
    (n : V.N) (r₃ : Realization (G:=J₂.C.H) J₂.space) (r₀ : Realization (G:=O.group) O.P)
    (e : Encodes A₂ J₂.space n r₃ O.P (Signs.host J₂ A₂ W n) w) :
    Skew V.toSets n.next.val r₃.R r₃.M r₀.R r₀.M (O.P.put O.group.id) w := by
  apply Canonical.skew (accepts O r₀) r₀.group
  intro X M o I a u f v m
  let G := Conjugation.group a.1
  have h : Abelian G := Discrete.abelian a
  obtain ⟨C⟩ := cube h V.omega
  obtain ⟨ψ,d,l,t,b⟩ := shared_guest C r₀ v m
  obtain ⟨p,i,g⟩ := Passage.fixed J₂ A₂ W c h u d l t
  obtain ⟨q,j,k⟩ := Summands.into r₃ p i
  refine ⟨q,j,?_⟩
  intro x v
  let s := Values.fill C x
  obtain ⟨z,fz⟩ := Values.common_image J₂ A₂ C p s
  obtain ⟨y,u,a,h⟩ := place r₃ A₂ n z
  refine ⟨y,u,?_,?_⟩
  · intro i hi
    let r : V.N := ⟨i,V.omega_ord.1 _ n.next.nat _ hi⟩
    let t : Point G := ⟨_,(v.2 i hi).1⟩
    have b : atN C s r = t := by
      unfold s
      rw [Values.at_fill,ev_map v (show V.mem r.val n.next.val from hi)]
      exact Point.read_v t
    rw [a i hi]
    exact (congrArg (fun v => J₂.space.put (Point.v v)) ((fz r).trans (congrArg p.val b))).trans
      (k t).symm
  have o : Signs.Follows C A₂ p n.next s (decode A₂ J₂.space n y) :=
    fun i l => (h i (N.lt_next_iff.mp l)).trans (fz i)
  rw [e _ u,g s _ o]
  exact b x v

end Canonical
end Interval
end IU1636.Relative

import CanonicalMixed1636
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

def trunc (C : Cube G V.omega) (n : V.N) (x : Point C.H) :=
  vec V n.next.val (fun i => (C.get x i).v)

theorem components (C : Cube G V.omega) (x : Point C.H) :
    InternalFn V (fun i => (C.get x i).v) :=
  fun a => (C.df (DG.const _ _) a).val

theorem truncD (C : Cube G V.omega) (n : V.N) {x : 𝒳 → Point C.H} (d : DG 𝒞 x) :
    DF 𝒞 (fun z => trunc C n (x z)) :=
  vectorsDF (φ:=fun z i => (C.get (x z) i).v) (fun z => components C (x z))
    (C.df d.up.up (DF.here _)).val

theorem trunc_map (C : Cube G V.omega) (n : V.N) (x : Point C.H) :
    V.Map (trunc C n x) n.next.val G.carrier :=
  vector (components C x) (fun _ _ => Point.mem _)

theorem trunc_at (C : Cube G V.omega) (n : V.N) (x : Point C.H) {i : V.N} (a : i < n.next) :
    V.app (trunc C n x) i.val = (atN C x i).v :=
  Interval.value (components C x) a

theorem trunc_eq {x y : Point C.H} (e : ∀ i, i ≤ n → atN C x i = atN C y i) :
    trunc C n x = trunc C n y := by
  apply V.map_ext (trunc_map C n x) (trunc_map C n y)
  intro i a
  let j : V.N := ⟨i,V.omega_ord.1 _ n.next.nat _ a⟩
  exact (trunc_at C n x (i:=j) a).trans ((congrArg Point.v (e j (N.lt_next_iff.mp a))).trans
    (trunc_at C n y (i:=j) a).symm)

theorem trunc_fill (C : Cube G V.omega) (m : V.Map t n.next.val G.carrier) :
    trunc C n (Values.fill C t) = t := by
  apply V.map_ext (trunc_map C n _) m
  intro i a
  let j : V.N := ⟨i,V.omega_ord.1 _ n.next.nat _ a⟩
  refine (trunc_at C n _ (i:=j) a).trans ?_
  rw [Values.at_fill]
  exact (Network.read_eq (ev_mem m a)).trans (ev_map m a)

theorem trunc_triple {x y z : Point C.H} {i : V.N} (a : i ≤ n)
    (e : FiniteForm.Triple C n i x y z) :
    AddAt V.toSets n.next.val i.val (trunc C n x) (trunc C n y) (trunc C n z) G.mul := by
  have l := N.lt_next_iff.mpr a
  constructor
  · rw [trunc_at C n x l,trunc_at C n y l,trunc_at C n z l,e.1]
    rfl
  intro j h u
  let k : V.N := ⟨j,V.omega_ord.1 _ n.next.nat _ h⟩
  have b : k < n.next := h
  obtain ⟨v,w⟩ := e.2 k (N.lt_next_iff.mp b) (fun a => u (congrArg N.val a))
  change V.app _ k.val = V.app _ k.val ∧ V.app _ k.val = V.app _ k.val
  rw [trunc_at C n x b,trunc_at C n y b,trunc_at C n z b,←v,←w]
  exact ⟨rfl,rfl⟩

end Canonical
end Interval
end IU1636.Relative

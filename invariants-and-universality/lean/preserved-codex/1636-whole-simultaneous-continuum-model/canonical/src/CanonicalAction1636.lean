import CanonicalJoint1636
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

theorem vanishes (e : Encodes C P₁ n r₁ R φ w) (h : Alternating C n.next φ) :
    Vanishes V.toSets n.next.val r₁.R (R.put D.id) w := by
  intro x m i j b c v
  let l : V.N := ⟨j,V.omega_ord.1 _ n.next.nat _ c⟩
  let k : V.N := ⟨i,V.omega_ord.1 _ l.nat _ b⟩
  have a : k < l := b
  have p := N.lt_next_iff.mp (show l < n.next from c)
  have u : atN C (decode C P₁ n x) k = atN C (decode C P₁ n x) l := by
    rw [at_decode _ _ _ (a.le.trans p) m,at_decode _ _ _ p m]
    exact congrArg (fun z => Point.read G (P₁.read z)) v
  rw [e _ m,h _ k l a c u]
  rfl

theorem accepts (O : Output V) (r : Realization (G:=O.group) O.P) : Accepts V.toSets r.R r.M := by
  intro X M o J a b
  obtain ⟨q,i⟩ := O.embeds (Conjugation.group a.1) (Discrete.abelian a) b
  obtain ⟨f,e,_⟩ := Summands.into r q i
  exact ⟨f,e⟩

theorem place (r : Realization (G:=G) P₁) (C : Cube G V.omega) (n : V.N)
    (z : Point C.H) :
    ∃ y, V.Map y n.next.val r.R ∧
      (∀ i, V.mem i n.next.val → V.app y i = P₁.put (C.get z i).v) ∧
      ∀ i, i ≤ n → atN C (decode C P₁ n y) i = atN C z i := by
  obtain ⟨y,m,e⟩ := V.func n.next.val r.R (fun i => P₁.put (C.get z i).v)
    (P₁.encode (C.df (DG.const _ _) (DF.input V)).val)
    (fun _ _ => (r.domain _).mpr ⟨_,Point.mem _,rfl⟩)
  have a (i) (t : V.mem i n.next.val) : V.app y i = P₁.put (C.get z i).v :=
    (ev_map m t).symm.trans (e _ t)
  exact ⟨y,m,a,fun _ h => belongs C P₁ n h m (a _ (N.lt_next_iff.mpr h))⟩

theorem into_compose (m : V.Map f X U) (q : Into V.toSets U L₀ Y M p) :
    ∃ h, V.Map h X Y ∧ ∀ x, V.mem x X → V.app h x = V.app p (V.app f x) := by
  obtain ⟨h,k,e⟩ := V.func X Y (fun x => V.ev p (V.ev f x)) (by cells1634)
    (fun _ u => ev_mem q.1 (ev_mem m u))
  refine ⟨h,k,fun x u => ?_⟩
  rw [←ev_map k u,e _ u,ev_map m u,ev_map q.1 (m.2 _ u).1]

end Canonical
end Interval
end IU1636.Relative

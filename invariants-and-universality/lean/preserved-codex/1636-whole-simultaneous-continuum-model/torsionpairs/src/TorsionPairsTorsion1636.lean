import TorsionPairsSeries1636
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
namespace TorsionPairs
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

def Tor (x : Point G) := ∃ n : V.N, 0 < n ∧ power x n = 1

theorem tor (a : Abelian G) : Cyclic.Group (Tor (G:=G)) := by
  refine ⟨?_,⟨1,zero_lt_one,Exponents.unit _⟩,?_,?_⟩
  · intro _ _ _ u
    apply DP.exN
    exact (DP.ltN (DN.const _ _) (DN.read (DF.here _))).both
      (IU16410.DP.eqG (internal_power u.up (DN.read (DF.here _))) (DG.const _ _))
  · rintro x y ⟨n,b,h⟩ ⟨m,c,k⟩
    exact ⟨_,mul_pos b c,by rw [Exponents.prod (a x y),Exponents.mul,h,Exponents.unit,
      mul_comm n m,Exponents.mul,k,Exponents.unit,mul_one]⟩
  rintro x ⟨n,b,h⟩
  exact ⟨n,b,by rw [Exponents.inv,h,inv_one]⟩

theorem tor_borel (l : Law P₁) : BorelSet P₁ Tor := by
  intro Z A x a u
  have s := a.some (L₀:=fun i t => power (x t) (N.read V i).next = 1)
    (V.refl_bound V.omega)
    (fun i t => IU16410.DP.eqG (internal_power (u.dg t) (DN.read i).next) (DG.const _ _))
    (fun _ _ => power_test l a u _)
  apply s.congr
  intro t _
  constructor
  · rintro ⟨i,_,b⟩
    exact ⟨_,N.pos (N.next_ne _),b⟩
  rintro ⟨n,b,h⟩
  obtain ⟨i,rfl⟩ := n.pred.resolve_left b.ne'
  exact ⟨_,i.nat,by rwa [N.read_val]⟩

theorem killed_later (L : Factorial V) (a : power x' (L.val i') = 1)
    (e : i' ≤ j') : power x' (L.val j') = 1 := by
  obtain ⟨k,rfl⟩ := N.gap e
  refine N.ind (P:=fun n => power x' (L.val (i'+n)) = 1)
    (IU16410.DP.eqG (internal_power (DG.const _ _) (L.df (by expo1636))) (DG.const _ _)) ?_ ?_ k
  · rwa [add_zero]
  intro n h
  rw [N.addS,L.step,Exponents.mul,h,Exponents.unit]

theorem killed (L : Factorial V) (h : Tor x') :
    Late (V:=V) fun n => power x' (L.val n) = 1 := by
  obtain ⟨n,b,a⟩ := h
  obtain ⟨k,e⟩ := L.divides b
  exact ⟨n,fun _ s => killed_later L (by rw [e,Exponents.mul,a,Exponents.unit]) s⟩

theorem tor_map (q : Arrow G H) (h : Tor x') : Tor (q.val x') := by
  obtain ⟨n,b,e⟩ := h
  exact ⟨_,b,by rw [←q.pow,e,q.one]⟩

variable (S₁ : Series D₁ F₁ C₁)
theorem holds (a : power y₁ (D₁.val i') = 1) (b : power y₂ (D₁.val i') = 1) :
    Late (V:=V) fun j => S₁.val j y₁ y₂ = S₁.val i' y₁ y₂ := by
  refine ⟨i',?_⟩
  intro j e
  obtain ⟨k,rfl⟩ := N.gap e
  refine N.ind (P:=fun n => S₁.val (i'+n) y₁ y₂ = S₁.val i' y₁ y₂)
    (IU16410.DP.eqG (S₁.df (by expo1636) (DG.const _ _) (DG.const _ _)) (DG.const _ _))
    (by rw [add_zero]) ?_ k
  intro n h
  have l : i' ≤ i'+n := le_add_of_nonneg_right n.nonneg
  rw [N.addS,S₁.step,h,F₁.quiet _ _ _ (by rw [←C₁.repeat_at (i'+n).nat,
    killed_later _ a l,C₁.one (i'+n).nat]) (by rw [←C₁.repeat_at (i'+n).nat,
    killed_later _ b l,C₁.one (i'+n).nat]),mul_one]
end TorsionPairs
end Interval
end IU1636.Relative

import BasicLayer1636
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
namespace Basic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}

theorem propagate (g : Abelian G) (k : Cyclic.Group K) (h : PrimeLayer K n)
    (a : ¬ Layer K n x) (e : Layer K n (power x j)) (y : Point G) :
    Layer K n (power y j) := by
  obtain ⟨m,f⟩ := (layer g k n).period x
  obtain ⟨l,w⟩ := f.2 n (included k n x)
  obtain ⟨p,q⟩ := factor_nonzero h.1 w
  obtain ⟨z,b⟩ := h.2.2 l q (w.symm ▸ smaller (f.one a p) q) y
  have i := k.pow b m
  rw [prod (g _ _),Exponents.inv,←Exponents.mul,mul_comm l m,←w] at i
  obtain ⟨u,rfl⟩ := f.2 j e
  rw [Exponents.mul]
  exact (layer g k n).pow (show Layer K n (power y m) from ⟨z,i⟩) _

structure Primitive (K : Point G → Prop) (n : V.N) (x : Point G) (m : V.N) : Prop where
  prime : PrimeLayer K n
  outside : ¬Layer K n x
  pos : 0 < m
  killed : power x m = 1
  early : ∀ y i, 0 < i → i < m → power y i = 1 → Layer K n y

theorem primitive (k : Cyclic.Group K) (s : All G) (h : PrimeLayer K n) :
    ∃ x m, Primitive K n x m := by
  obtain ⟨x,b⟩ := h.2.1
  obtain ⟨m,p,q⟩ := s x
  obtain ⟨j,⟨u,y,a,c⟩,e⟩ := least (P:=fun j => 0 < j ∧ ∃ y, ¬ Layer K n y ∧ power y j = 1)
    (by
      apply DP.both (DP.ltN (DN.const _ _) (DN.read (DF.input _)))
      apply IU16410.DP.exG
      exact (layerD k.1 (DN.const _ _) (DG.read (DF.here _))).neg.both
        (IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (DN.read DF.input1)) (DG.const _ _)))
    ⟨m,p,x,b,q⟩
  exact ⟨y,j,h,a,u,c,fun z i r t v => Classical.byContradiction
    fun w => t.not_ge (e i ⟨r,z,w,v⟩)⟩

theorem Primitive.reduced (a : Primitive K n x m) (g : Abelian G)
    (k : Cyclic.Group K) (p : Pure (whole G) K)
    (b : 0 < i) (e : i < m) (d : K (power y i)) : Layer K n y := by
  obtain ⟨z,u,h⟩ := p y i True.intro d
  have f := a.early (y*z⁻¹) i b e (by rw [prod (g _ _),Exponents.inv,h,mul_inv_cancel])
  have l := (layer g k n).times f (contains n u)
  rwa [inv_mul_cancel_right] at l
end Basic
end Interval
end IU1636.Relative

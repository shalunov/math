import PaletteHost1636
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
namespace Summands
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

theorem small (B : Sparse.Sum G I) (u : V.AtMost I V.omega)
    (v : V.AtMost G.carrier V.omega) : V.AtMost B.H.carrier V.omega := by
  obtain ⟨F,t⟩ := subsets (product_low (cross_spec V _ _) (omegaInf V) u v)
  obtain ⟨f,m,e⟩ := V.func B.H.carrier F (Sparse.graph V I G.carrier G.id)
    (graphD _ _ _ _ (DF.input V)) (fun _ h =>
      (t.iff _).mpr (fin_iff.mp (graph_fin ((B.carrier _).mp h))))
  refine IU16410.ZFCModel.trans ⟨f,m,?_⟩ t.low
  intro x y a b h
  apply graph_ext ((B.carrier _).mp a).1 ((B.carrier _).mp b).1 (o:=G.id)
  rw [←e _ a,←e _ b,ev_map m a,ev_map m b,h]

def Valid (B : Sparse.Sum C.G V.omega) (x : Point B.H) :=
  ∀ i : V.N, power (B.get x i.val) i = 1

theorem subgroup (B : Sparse.Sum C.G V.omega) : Cyclic.Group (Valid B) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ ctx _ h
    unfold Valid
    apply DP.allN
    have i := DN.read (DF.here ctx)
    exact IU16410.DP.eqG (internal_power (B.df h.up i) i) (DG.const _ _)
  · intro i
    rw [B.one i.nat,unit]
  · intro x y a b i
    rw [B.times i.nat,prod (C.swap _ _),a i,b i,one_mul]
  intro x a i
  rw [B.inverse i.nat,inv,a i,inv_one]

structure Alphabet (V : ZFCModel.{0}) where
  C : Circle V
  B : Sparse.Sum C.G V.omega
  L : GroupCode V
  r : Cosets.Restriction (Valid B) L

theorem alphabet (V : ZFCModel.{0}) : Nonempty (Alphabet V) := by
  obtain ⟨D⟩ := circle V
  obtain ⟨B⟩ := direct_sum D.swap V.omega
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (subgroup (C:=D) B)
  exact ⟨⟨D,B,H,r⟩⟩

end Summands
end Interval
end IU1636.Relative

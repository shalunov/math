import SkewTables1636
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

theorem least {P : V.N → Prop} (d : DP (singleC V) (fun t => P (N.read V t)))
    (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨X,e⟩ := V.defineSet V.omega _ d
  have w (n : V.N) : V.mem n.val X ↔ P n := by
    simpa only [N.read_val,and_iff_right n.nat] using e n.val
  obtain ⟨n,p⟩ := h
  obtain ⟨x,a,b⟩ := V.laws.foundation X (nonempty_set ((w n).mpr p))
  let t := N.mk x ((e _).mp a).1
  exact ⟨t,(w t).mp a,fun m c => le_of_not_gt (fun k => b _ k ((w m).mpr c))⟩

def Layer (K : Point G → Prop) (n : V.N) (x : Point G) :=
  ∃ y, K (x*(power y n)⁻¹)

theorem layerD (d : Definable K) {x : 𝒳 → Point G} {n : 𝒳 → V.N}
    (a : DN 𝒞 n) (b : DG 𝒞 x) :
    DP 𝒞 (fun z => Layer K (n z) (x z)) := by
  apply IU16410.DP.exG
  exact d (b.up.mul (internal_power (DG.read (DF.here _)) a.up).inv)

theorem contains (n : V.N) (a : K x) : Layer K n x :=
  ⟨1,by rw [Exponents.unit,inv_one,mul_one];exact a⟩

theorem included (k : Cyclic.Group K) (n : V.N) (x : Point G) :
    Layer K n (power x n) := ⟨x,by rw [mul_inv_cancel];exact k.one⟩

theorem layer (g : Abelian G) (k : Cyclic.Group K) (n : V.N) : Cyclic.Group (Layer K n) := by
  let _ : CommGroup (Point G) := { (inferInstance : _root_.Group (Point G)) with mul_comm := g }
  refine ⟨fun x => layerD k.1 (DN.const _ _) x,contains n k.one,?_,?_⟩
  · rintro x y ⟨a,h⟩ ⟨b,i⟩
    refine ⟨a*b,?_⟩
    rw [prod (g _ _),mul_inv_rev,show x*y*((power b n)⁻¹*(power a n)⁻¹) =
      x*(power a n)⁻¹*(y*(power b n)⁻¹) by ac_rfl]
    exact k.times h i
  rintro x ⟨a,h⟩
  refine ⟨a⁻¹,?_⟩
  have e := k.inv h
  rw [mul_inv_rev,g] at e
  rw [Exponents.inv]
  exact e

theorem smaller (h : 1 < m) (a : 0 < j) : j < m*j := by
  have v := mul_lt_mul_of_pos_right h a
  rwa [one_mul] at v

def PrimeLayer (K : Point G → Prop) (n : V.N) :=
  0 < n ∧ (∃ x, ¬Layer K n x) ∧ ∀ m : V.N, 0 < m → m < n → ∀ x, Layer K m x

theorem prime (k : Cyclic.Group K) (h : ∃ n : V.N, 0 < n ∧ ∃ x, ¬ Layer K n x) :
    ∃ n, PrimeLayer K n := by
  obtain ⟨n,⟨a,b⟩,e⟩ := least (P:=fun n => 0 < n ∧ ∃ x, ¬Layer K n x) (by
    apply DP.both (DP.ltN (DN.const _ _) (DN.read (DF.input _)))
    apply IU16410.DP.exG
    exact (layerD k.1 (DN.read DF.input1) (DG.read (DF.here _))).neg) h
  exact ⟨n,a,b,fun m c i x => Classical.byContradiction fun z => i.not_ge (e m ⟨c,x,z⟩)⟩
end Basic
end Interval
end IU1636.Relative

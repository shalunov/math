import FiniteFormLinear1636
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
namespace FiniteForm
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

def Word (V : ZFCModel.{0}) (U X n t : V.obj) :=
  V.Map t n U ∧ ∀ i, V.mem i n → V.mem (V.ev t i) (V.ev X i)

theorem wordD {n x : 𝒳 → V.obj} (a : DF 𝒞 n) (b : DF 𝒞 x) :
    DP 𝒞 (fun t => Word V U X (n t) (x t)) :=
  (DP.graph b a (DF.const _ _)).both (DP.every ((DP.mem (DF.here _) a.up).imp
    (DP.mem (b.up.ev (DF.here _)) ((DF.const _ X).ev (DF.here _)))))

theorem words (U X n : V.obj) : ∃ W, ∀ x, V.mem x W ↔ Word V U X n x := by
  obtain ⟨B,b⟩ := V.map_space n U
  obtain ⟨W,e⟩ := V.defineSet B (Word V U X n) (wordD (DF.const _ _) (DF.input _))
  exact ⟨W,fun x => (e x).trans ⟨fun h => h.2,fun h => ⟨(b _).mpr h.1,h⟩⟩⟩

theorem bound (c : V.Equinum (V.power V.omega) V.omegaTwo) (u : V.AtMost U V.omegaTwo)
    (b : ∀ x, V.mem x W → Word V U X n.val x) : V.AtMost W V.omegaTwo := by
  have d := sub_bound (V.omega_ord.1 _ n.nat)
  have e := cross_low (IU16410.ZFCModel.trans d (sub_bound (inf_sub (inf_two V)))) u
  apply small_sets (omegaInf V) (IU16410.ZFCModel.trans e (sym_bound c))
    _ (inf_two V) (IU16410.small_of_equinum c)
  intro t h
  have m := (b t h).1
  exact ⟨(V.laws.power_spec _ _).mp (Discrete.contained m),
    IU16410.ZFCModel.trans (graph_size m) d⟩

def Aligned (V : ZFCModel.{0}) (M n i x y z : V.obj) :=
  V.ev z i = V.ev (V.ev M i) (V.ordered (V.ev x i) (V.ev y i)) ∧
  ∀ j, V.mem j n → j ≠ i → V.ev x j = V.ev y j ∧ V.ev x j = V.ev z j

theorem alignedD {n i x y z : 𝒳 → V.obj} (a : DF 𝒞 n) (b : DF 𝒞 i)
    (p : DF 𝒞 x) (q : DF 𝒞 y) (r : DF 𝒞 z) :
    DP 𝒞 (fun t => Aligned V M (n t) (i t) (x t) (y t) (z t)) := by
  unfold Aligned
  apply DP.both (DP.eq (r.ev b) (((DF.const _ M).ev b).ev ((p.ev b).ordered (q.ev b))))
  apply DP.every
  exact (DP.mem (DF.here _) a.up).imp ((DP.eq (DF.here _) b.up).neg.imp
    ((DP.eq (p.up.ev (DF.here _)) (q.up.ev (DF.here _))).both
      (DP.eq (p.up.ev (DF.here _)) (r.up.ev (DF.here _)))))

end FiniteForm
end Interval
end IU1636.Relative

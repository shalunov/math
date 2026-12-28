import ValuesWitness1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

def Prescribed (J : Engine O) (B : Cube J.C.H V.omega) (n : V.N) :=
  Internal (J.base B n) ∧ Regular (chart B J.space) O.P (J.base B n) ∧
  Linear B n (J.base B n) ∧
  (∀ U X M, V.AtMost U V.omegaTwo → (∀ i, V.mem i n.next.val → Axis V U X M i) →
    ∀ φ : V.obj → Point O.group, InternalFn V (fun t => (φ t).v) → Form U X M n.next.val φ →
      ∃ L : Label J.U.H X M n.next.val,
      ∀ t, Word V U X n.next.val t → ∃ z,
      (∀ i : V.N, atN B z i = imageAt J.C n L i.val (V.ev t i.val)) ∧ J.base B n z = φ t) ∧
  (∀ G : GroupCode V, ∀ C : Cube G V.omega, Abelian G → V.AtMost G.carrier (V.power V.omega) →
    ∀ φ : Point C.H → Point O.group, Internal φ → Linear C n φ →
      ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x z, (∀ i, i ≤ n → atN B z i = p.val (atN C x i)) → J.base B n z = φ x)

theorem prescribed (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) :
    ∃ (O : Output V) (J : Engine O) (B : Cube J.C.H V.omega),
      Law J.space ∧ ∀ n, Prescribed J B n := by
  obtain ⟨O⟩ := output V
  obtain ⟨J⟩ := engine O d
  obtain ⟨B⟩ := cube J.C.swap V.omega
  exact ⟨O,J,B,Palette.array_law J.C (V.refl_bound _) J.U.law,
    fun n => ⟨J.baseD B n,J.regular B n,J.linear B n,
      fun _ _ _ u h φ => realizes J B n c u h (φ:=φ),
      fun _ C a u φ => shared J B C n c a u (φ:=φ)⟩⟩

theorem model (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Operation.Combined M.toSets ∧
    ∃ (O : Output M) (J : Engine O) (B : Cube J.C.H M.omega),
      Law J.space ∧ ∀ n, Prescribed J B n := by
  obtain ⟨M,m,a⟩ := Operation.realized (named_stages h)
  have z := Charts.core a.1.1.1.1.1.1.1
  obtain ⟨_,_,c,_⟩ := z.1
  exact ⟨M,m,a,prescribed c z.2.2.2⟩

end Values
end Interval
end IU1636.Relative

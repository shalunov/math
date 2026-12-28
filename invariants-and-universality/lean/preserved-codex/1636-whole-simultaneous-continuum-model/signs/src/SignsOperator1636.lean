import SignsCode1636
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
namespace Signs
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

structure Operator (C : Cube G V.omega) (B : Cube D V.omega) where
  stage : V.obj → V.N → Point C.H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {t : 𝒳 → V.obj} {i : 𝒳 → V.N} {x : 𝒳 → Point C.H},
    DF 𝒞 t → DN 𝒞 i → DG 𝒞 x → DG 𝒞 (fun z => stage (t z) (i z) (x z))
  zero : ∀ t, V.mem t (codes C.H D) → stage t 0 = act C.H D t
  next : ∀ t, V.mem t (codes C.H D) → ∀ k, stage t k.next = insert C B (stage t k) k

theorem operator (C : Cube G V.omega) (B : Cube D V.omega) : Nonempty (Operator C B) := by
  have a (t : V.obj) (k : V.N) : Internal (insert C B (act C.H D t) k) :=
    fun x => evalD C B (DN.const _ _) (DF.const _ _) x
  obtain ⟨s⟩ := schedule (X:=codes C.H D) (b:=advance C B)
    (fun i d => advanceD C B i d) (fun k t _ => saved (a t k))
  refine ⟨⟨fun t i => act C.H D (s.val t i),fun b i x => actD (s.df b i) x,?_,?_⟩⟩
  · intro t b
    rw [s.zero _ b]
  intro t b k
  rw [s.more _ b]
  exact recover (a _ _)

namespace Operator
variable (W : Operator C B)
theorem internal (t : V.obj) (i : V.N) : Internal (W.stage t i) :=
  fun a => W.df (DF.const _ _) (DN.const _ _) a

def alt (φ : Point C.H → Point D) (i : V.N) := W.stage (save φ) i

theorem start {φ : Point C.H → Point D} (d : Internal φ) : W.alt φ 0 = φ :=
  (W.zero _ (saved d)).trans (recover d)

theorem step {φ : Point C.H → Point D} (d : Internal φ) (k : V.N) :
    W.alt φ k.next = insert C B (W.alt φ k) k := W.next _ (saved d) k

end Operator
end Signs
end Interval
end IU1636.Relative

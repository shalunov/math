import AdicElements1636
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
namespace Adic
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
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

namespace Completion
variable (L : Completion F P₁)

def limit (φ : V.N → Point G) := L.q.val (Point.read L.T (assemble L.C φ).v)

theorem limitD {φ : 𝒳 → V.N → Point G}
    (d : ∀ t, SequenceD (φ t))
    (h : ∀ {k : (𝒳 × V.obj) × V.obj → V.N}, DN (bindC (bindC 𝒞)) k →
      DG (bindC (bindC 𝒞)) (fun t => φ t.1.1 (k t))) :
    DG 𝒞 (fun t => L.limit (φ t)) :=
  L.q.df (DG.read (assembleD L.C (φ:=φ) d h).val)

theorem represents {φ : V.N → Point G} (d : SequenceD φ) (h : Coherent F φ) :
    L.r.val (Point.read L.T (assemble L.C φ).v) = assemble L.C φ := by
  apply L.r.back
  intro i
  rw [at_assemble _ d,at_assemble _ d]
  exact h i

theorem reduction {φ : V.N → Point G} (d : SequenceD φ) (h : Coherent F φ) (i : V.N) :
    Cong (F.val i) (L.val (L.limit φ) i) (φ i) := by
  have a := (same L.r L.q (L.q.sectionAt (L.limit φ)) (Point.read L.T (assemble L.C φ).v)).mp
    (L.q.back _) i
  rw [L.represents d h,at_assemble _ d] at a
  exact a

theorem limit_plot {φ : V.obj → V.N → Point G} (a : Family V Z A)
    (d : ∀ t, SequenceD (φ t))
    (h : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {t : 𝒳 → V.obj} {i : 𝒳 → V.N},
      DF 𝒞 t → DN 𝒞 i → DG 𝒞 (fun z => φ (t z) (i z)))
    (v : ∀ t, Coherent F (φ t))
    (s : ∀ i, Sample P₁ Z A (fun t => φ t i)) :
    Sample L.Q Z A (fun t => L.limit (φ t)) := by
  apply L.cast a
  apply L.induced.mpr
  simp only [L.represents (d _) (v _)]
  apply samples
  · intro _ _ t u
    exact (assembleD L.C (φ:=fun z => φ (t z)) (fun z => d _) (fun i => h u.up.up i)).val
  intro i
  simp only [at_assemble _ (d _)]
  exact s i
end Completion

end Adic
end Interval
end IU1636.Relative

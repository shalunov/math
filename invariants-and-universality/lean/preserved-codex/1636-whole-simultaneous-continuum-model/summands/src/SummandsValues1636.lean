import SummandsUniversal1636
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}

def Compatible (x : Point G) (y : Point H) :=
  ∀ k : V.N, power x k = 1 → power y k = 1

theorem coincide (h : Compatible x' z') (a : power x' i' = power x' k') :
    power z' i' = power z' k' := by
  have e (j l : V.N) (t : power x' j = power x' (j+l)) :
      power z' j = power z' (j+l) := by
    rw [Exponents.add] at t
    have b : power x' l = 1 := mul_left_cancel (t.symm.trans (mul_one _).symm)
    rw [Exponents.add,h _ b,mul_one]
  rcases le_total i' k' with l|l
  · obtain ⟨k,rfl⟩ := N.gap l
    exact e _ _ a
  obtain ⟨k,rfl⟩ := N.gap l
  exact (e _ _ a.symm).symm

namespace Alphabet
variable (A' : Alphabet V)

theorem count : V.AtMost A'.L.carrier V.omega :=
  IU16410.ZFCModel.trans (sub_bound A'.r.sub) (small A'.B (V.refl_bound _) A'.C.count)

theorem comm : Abelian A'.L := by
  intro x y
  apply A'.r.inj
  rw [A'.r.times,A'.r.times,A'.B.abelian]

def project (n : V.N) : Arrow A'.L A'.C.G where
  val x := A'.B.get (A'.r.val x) n.val
  df h := A'.B.df (A'.r.df h) (DF.const _ _)
  times x y := by rw [A'.r.times,A'.B.times n.nat]

theorem generator (u : 0 < n') :
    ∃ y : Point A'.L, power y n' = 1 ∧ (A'.project n').val y = root A'.C n' u := by
  let a := root A'.C n' u
  let t := A'.B.atom n'.val a
  have h : power a n' = 1 := (A'.C.exact_order _ u).1
  have v : Valid A'.B t := by
    intro i
    unfold t
    rw [A'.B.at_atom _ _ i.nat]
    split
    · next e =>
        have : i = n' := by cases i;cases n';congr
        rwa [this]
    exact unit _
  refine ⟨Point.read A'.L t.v,?_,?_⟩
  · apply A'.r.inj
    rw [A'.r.pow,A'.r.back v,A'.r.one]
    change power ((A'.B.axis n'.val).val a) _ = _
    rw [←Arrow.pow,h,Arrow.one]
  change A'.B.get (A'.r.val _) n'.val = _
  rw [A'.r.back v,A'.B.at_atom _ _ n'.nat,ite_eq_left rfl]

end Alphabet

end Summands
end Interval
end IU1636.Relative

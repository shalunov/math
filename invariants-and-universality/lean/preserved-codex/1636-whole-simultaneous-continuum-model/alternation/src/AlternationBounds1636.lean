import AlternationSeenGroup1636
import AlternationSeenLie1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

open scoped commutatorElement
namespace GroupCase

theorem lower (g : Guesses V D) (u : ScaleAt V T) (a : Conjugation.Covers V.toSets E U)
    (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1) (d b c : Point G) (v : ⁅⁅b,c⁆,d⁆ ≠ 1)
    (e : Conjugation.Models G E) : V.AtMost T U := by
  apply (checks V).bound g u
  · intro H t
    obtain ⟨W,rfl,j⟩ := Conjugation.as_group a.1 t
    rw [tuples]
    exact nine_low j
  · intro H t
    obtain ⟨W,rfl,_⟩ := Conjugation.as_group a.1 t
    exact excludes W
  intro F
  let s := groupLetters h d b c v
  obtain ⟨A,r,m,l⟩ := stock s F
  obtain ⟨X,Y,f,I,P,J,w,t,p⟩ := Guest.group_quotient h d b c v e m l
  obtain ⟨Z,N,y,z⟩ := a.2 _ _ _ _ t w.bound
  obtain ⟨W,q,_⟩ := Conjugation.as_group a.1 y
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) q
  obtain ⟨D',k⟩ := group_read (G':=W) (fun _ _ => rfl) w p z
  exact ⟨_,y,_,rowsDF k.toReading F,seen k (r.extend w.start)⟩
end GroupCase

namespace LieCase
open Derivation (Ring Scaled)
variable {R' : Ring V}
theorem lower (g : Guesses V D) (u : ScaleAt V T) (a : Derivation.Covers V.toSets K A B e L E U)
    (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (d b c : Point R'.G) (v : R'.br (R'.br b c) d ≠ 1)
    (w : Scaled R' K A B e L E μ) (z' : Field V.toSets K A B z e)
    (l : V.AtMost K V.omegaTwo) : V.AtMost T U := by
  apply (checks V).bound g u
  · intro H m
    obtain ⟨S',rfl,t⟩ := Derivation.as_ring a.1 m
    rw [tuples]
    exact nine_low t
  · intro H m
    obtain ⟨S',rfl,_⟩ := Derivation.as_ring a.1 m
    exact excludes S'
  intro F
  let s := lieLetters h d b c v
  obtain ⟨S,r,m,j⟩ := stock s F
  obtain ⟨X,Y,f,I,P,J,N,H,t,p,q,o⟩ := Guest.lie_quotient h d b c v w z' l m j
  obtain ⟨Z,Q,i,M,y,z⟩ := a.2 _ _ _ _ _ _ p t.bound
  obtain ⟨O,k⟩ := Derivation.family_lie a.1 y
  let S' := Derivation.ringOf k
  obtain ⟨D',d'⟩ := lie_read (S':=S') rfl w t q o z
  exact ⟨S'.code,y,_,rowsDF d'.toReading F,seen (S':=S') d' (r.extend t.start)⟩
end LieCase

end Alternation
end Interval
end IU1636.Relative

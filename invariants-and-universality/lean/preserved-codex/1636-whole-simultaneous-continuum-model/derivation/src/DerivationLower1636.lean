import DerivationTransfer1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem generate_source (f : Field V.toSets K A B z e) (s : Alphabet V.toSets K L)
    (h : Failure V.toSets K A B e L E) (F : V.obj) :
    ∃ R' : Ring V, ∃ μ, Scaled R' K A B e L E μ ∧ ∃ a : Source R', a.F = F := by
  obtain ⟨X,P,o,I,M,H,g,q,w,hq,hw,b⟩ := h
  let R' := ringOf g.1
  exact ⟨R',_,scaled f s g,⟨⟨q,hq⟩,⟨w,hw⟩,F,R'.reverse _ _ (fun u => b (congrArg Point.v u))⟩,rfl⟩

theorem lower (g : Guesses V D) (u : ScaleAt V T) (f : Field V.toSets K A B z e)
    (b : V.AtMost K V.omegaTwo) (t : Alphabet V.toSets K L) (h : Failure V.toSets K A B e L E)
    (a : Covers V.toSets K A B e L E U) : V.AtMost T U := by
  apply (checks V).bound g u
  · intro H m
    obtain ⟨S',rfl,c⟩ := as_ring a.1 m
    change V.AtMost (eight V (hard V S'.code)) _
    rw [hard,Ring.code,datum,π₀_pair,π₀_pair]
    exact eight_low c
  · intro H m
    obtain ⟨S',rfl,_⟩ := as_ring a.1 m
    exact S'.excludes
  intro F
  obtain ⟨R',μ,r,s,rfl⟩ := generate_source f t h F
  obtain ⟨Y,d,ν,l,c,j,P,J,N,H,w,p⟩ := s.part r b f
  obtain ⟨Z,Q,i,M,m,e⟩ := a.2 _ _ _ _ _ _ w l
  obtain ⟨I,v⟩ := family_lie a.1 m
  obtain ⟨φ,k⟩ := into w.1 p v e
  exact ⟨_,m,s.send φ,s.sendDF φ,s.transfer c j k⟩

end Derivation
end Interval
end IU1636.Relative

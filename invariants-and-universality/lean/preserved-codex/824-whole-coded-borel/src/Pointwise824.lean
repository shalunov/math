import ParamBoard824
import WinBit824
import Analytic824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

variable {r : M.obj}
include h in
theorem pointwise (z : choice M) (cp : code M p) (rr : real M r) (t : turns M E) (W : M.obj) :
    ∃ (side : Bool) (U s : M.obj), strategy M U ∧ wins M E p r U side ∧
      real M s ∧ (onBit M s (zero h) ↔ side = true) ∧ describes h W s U := by
  obtain ⟨side,s,u,k⟩ := IU824Pick.fixed_parameter (M:=IU8111DC.Packed.modelOf h) h z cp rr
  obtain ⟨U,m,w⟩ := binary_winning_strategy (M:=IU8111DC.Packed.modelOf h) h u side k t
  obtain ⟨a,b,y,d⟩ := as_real h W side m
  exact ⟨side,U,a,m,w,b,y,d⟩

theorem pointwise_outward {N : Sets.{u}} (j : Inner M N) (z : choice M)
    (cp : code M p) (rr : real M r) (t : turns M E) (w : works M W) :
    ∃ (side : Bool) (U s : M.obj), strategy M U ∧ wins M E p r U side ∧
      real M s ∧ (onBit M s (zero j.inside) ↔ side = true) ∧ describes j.inside W s U ∧
      strategy N (j.i U) ∧ describes j.outside (j.i W) (j.i s) (j.i U) ∧
      wins N (j.i E) (j.i p) (j.i r) (j.i U) side ∧
      ∃ g, real M g ∧ certificate j (wins M E p r U side) g := by
  obtain ⟨side,U,s,m,v,a,b,k⟩ := pointwise j.inside z cp rr t W
  obtain ⟨u,e,g,rg,_,_,l⟩ := fixed_strategy j cp rr m E side
  exact ⟨side,U,s,m,v,a,b,k,u,describes_up j w a m k,e.mpr v,g,rg,l⟩
end Brief824.Degree

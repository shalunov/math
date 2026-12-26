import IU892InternalGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 870000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N S V FnV graphOf bit)
open IU821FO (pow pow_pos)
universe u
variable {X : Type u} [L.Structure X] {w r s c d k H f x y a b : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw


section
open IU823FO
def encoded {M : Model.{u}} (r : M.obj) := graphOf (bit (expand (M:=M) r))
theorem encD {M : Model.{u}} (s : M.obj) :
    V (base M) (fun x => encoded (M:=M) (read M s x)) :=
  (digitD (M:=M) ((V.const s).rd (V.root M))).tape.bit.graph
end

theorem enc_mem (hc : CantorSpace c w) (r : X) : encoded (M:=B) r ∈ₘ c := by
  obtain ⟨b,hb,bc⟩ := hc
  exact (bc _).mpr (tape_graph Z hw hb (expand (M:=B) r)).1

theorem enc_bits (hc : CantorSpace c w) (r : X) :
    bits Z hw (encoded (M:=B) r) = expand (M:=B) r := by
  obtain ⟨b,hb,_⟩ := hc
  exact (tape_graph Z hw hb (expand (M:=B) r)).2

theorem expand_map (hc : CantorSpace c w) (hf : MapTo f k H) (d : X) :
    ∃ g, MapTo g d c ∧ ∀ x y a, Get g x y → Get f x a → bits Z hw y = expand (M:=B) a := by
  obtain ⟨g,hg,t⟩ := internal_graph Z hw (d:=d) (c:=c)
    (F:=fun x => encoded (M:=B) (IU823FO.read B f x)) (encD (M:=B) f)
    (fun x _ => enc_mem Z hw hc (IU823FO.read B f x))
  refine ⟨g,hg,fun x y a gy fa => ?_⟩
  have e : y = encoded (M:=B) a := (t x y gy).trans
    (congrArg (encoded (M:=B)) (read_get Z hw hf fa))
  exact (congrArg (bits Z hw) e).trans (enc_bits Z hw hc a)

#print axioms expand_map
end IU892Transfer

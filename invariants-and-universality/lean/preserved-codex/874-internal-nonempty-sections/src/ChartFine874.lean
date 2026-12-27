import ChartSection874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU.SmallTests
open IU.SmallTests.DMeasure
open IU821FO (Cyl pow stretch)
open IU892Transfer (native bits Fair)
variable {X : Type u} [L.Structure X] {w mu c a b s x y K T : X}
variable (Z : IU.SmallTests.ZF X) (hw : Omega w)
local notation "R" => native Z hw

theorem to_dyadic (hm : Probability mu c w) (d : N R) (o : X) (ho : One o)
    (h : PositiveAt mu a o d.v) : PositiveAt mu a (1 : N R).v (pow d).v := by
  rw [IU892Transfer.uniq_one Z hw ho] at h
  obtain ⟨v,m,g⟩ := h
  have q : RatCode (1 : N R).v (pow d).v w :=
    ⟨(1 : N R).ok,(pow d).ok,(0 : N R).v,IU821FO.pow_pos d⟩
  exact ⟨v,m,(hm.choose_spec.2.2.1 _ _ m).2.1 _ _ _ _ q g (IU892Transfer.rat_one Z hw d)⟩

theorem fine_coin (hc : CantorSpace c w) (h : Fair Z hw mu c) : Fine mu c w := by
  intro d m
  let i : N R := ⟨d,m⟩
  refine ⟨d,m,?_⟩
  rintro s a ⟨b,n,hb,_,g⟩ e t o ho k
  have u : n = d := by
    apply Z.ext
    intro l
    exact ⟨fun p => (g.1.2.1 _ p).elim fun _ v => e.domain v,
      fun p => (e.2.1 _ p).elim fun _ v => g.1.domain v⟩
  subst n
  obtain ⟨b',hb',q⟩ := hc
  have eq := Z.ext (a:=b) (b:=b') fun x => (IU892Transfer.binary_cases Z hw hb x).trans
    (IU892Transfer.binary_cases Z hw hb' x).symm
  subst b'
  exact ir _ ((IU892Transfer.fair_cylinder Z hw h hb q i g t 1 i).mp
    (to_dyadic Z hw h.1 i o ho k))

#check IU892Transfer.Fair
#check IU821FO.slice_local
#check IU821FO.embeds_iff
#check IU892Transfer.ordered
#check IU.SmallTests.DMeasure.Level.borel

#print axioms to_dyadic
#print axioms fine_coin
end IU874.Link

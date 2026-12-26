import IU892FairCertificate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N bit bitIn graphOf)
open IU821FO (Cyl Level)
universe u
variable {X : Type u} [L.Structure X] {w b c mu a s x y : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

theorem tape_graph (hb : Binary b) (r : Tape) :
    MapTo (graphOf (bit r)) w b ∧ bits Z hw (graphOf (bit r)) = r := by
  have g := (bitIn r).graph
  have f := graph_map Z hw g
  have m : MapTo (graphOf (bit r)) w b := by
    refine ⟨f.1, fun i t e => ?_⟩
    let n : N B := ⟨i,f.1.domain e⟩
    rw [f.single e (graph_at Z hw g n)]
    apply (binary_cases Z hw hb _).mpr
    unfold bit
    split
    · exact .inr rfl
    · exact .inl rfl
  exact ⟨m,IU823FO.Real.by_bit fun i =>
    IU823FO.N.ext (m.single (bit_get Z hw hb m i) (graph_at Z hw g i))⟩

theorem bits_injective (hb : Binary b) (hx : MapTo x w b) (hy : MapTo y w b)
    (h : bits Z hw x = bits Z hw y) : x = y := by
  apply Z.mapExt hx.1 hy.1
  intro i hi p q a d
  let n : N B := ⟨i,hi⟩
  have e := bit_get Z hw hb hx n
  rw [h] at e
  exact (hx.single a e).trans (hy.single (bit_get Z hw hb hy n) d)

theorem cylinder_word (hb : Binary b) (hc : PowerOf c w b) (n : N B)
    (hs : MapTo s n.v b) :
    ∃ v, Level n v ∧ ∀ y, y ∈ₘ c → (Sub s y ↔ Cyl (bits Z hw y) n = v) := by
  have hz := (binary_cases Z hw hb _).mpr (.inl rfl)
  obtain ⟨x,hx,h⟩ := BM.pad Z hs (hw.closed Z n.ok) hz
  refine ⟨Cyl (bits Z hw x) n,⟨_,rfl⟩,fun y hy => ?_⟩
  have f := (hc y).mp hy
  refine ⟨fun t => IU821FO.cyl_eq (sub_agree Z hw f hx hb n hs t h),fun t => ?_⟩
  have ag : IU821FO.Agree (bits Z hw x) (bits Z hw y) n :=
    IU821FO.agreeCyl (by rw [← t]; exact IU821FO.own _ _)
  intro p hp
  obtain ⟨i,z,hi,e⟩ := hs.1.1 p hp
  let j : N B := ⟨i,hw.closed Z n.ok i hi⟩
  have r := bit_get Z hw hb hx j
  rw [ag j hi] at r
  apply (e.read Z _).mp
  rw [hx.single (BM.sub_read h (show Get s i z from ⟨p,e,hp⟩)) r]
  exact bit_get Z hw hb f j

/-- Every original binary graph-cylinder has exactly its dyadic
fair mass, including the empty prefix and internal lengths. -/
theorem fair_cylinder (hm : Fair Z hw mu c) (hb : Binary b) (hc : PowerOf c w b)
    (n : N B) (hs : MapTo s n.v b) (h : Cylinder a s c) (i j : N B) :
    PositiveAt mu a i.v (IU821FO.pow j).v ↔ IU821FO.stretch i n < IU821FO.pow j := by
  obtain ⟨v,hv,t⟩ := cylinder_word Z hw hb hc n hs
  exact hm.2 n 1 (fun u => u = v) (IU821FO.Card.one fun _ => Iff.rfl)
    (fun _ e => e.symm ▸ hv) a (fun y => (h y).trans (and_congr_right (t y))) i j

#check fair_cylinder
#print axioms tape_graph
#print axioms bits_injective
#print axioms fair_cylinder
end IU892Transfer

import FixedHands
/-! The union has precisely the inputs mentioned by the given roster.
Countability is internal, including for nonstandard finite hands. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {A : Stock V} {D R I X : V.obj}

def Mentioned (V : ZFCModel.{0}) (R x : V.obj) :=
  ∃ H, Listed V R H ∧ V.mem x H

theorem union_bound (h : V.sub I A.hands) (k : Count V I) : Count V (V.sUnion I) := by
  obtain ⟨B,b⟩ := V.relate I (V.sUnion I) (V.env I)
    (fun z => V.mem (z 1) (z 0)) (by int16410)
  change V.Rel I (V.sUnion I) B (fun H x => V.mem x H) at b
  refine cover_bound (r := B) (omegaInf V) k ?_ ?_
  · intro x hx
    obtain ⟨H,hH,a⟩ := (V.laws.union_spec _ _).mp hx
    exact ⟨H,hH,(b.2 _ _ hH hx).mpr a⟩
  · intro H hH U u
    have sub : V.sub U H := by
      intro x hx
      obtain ⟨a,t⟩ := (u _).mp hx
      exact (b.2 _ _ hH a).mp t
    obtain ⟨n,hn,e⟩ := ((A.handsets _).mp (h _ hH)).2
    exact trans (sub_bound sub) (trans (small_of_equinum e) (sub_bound (V.omega_ord.1 _ hn)))

structure Support (A : Stock V) (D R I X : V.obj) : Prop where
  image : Image V D I
  hands : V.sub I A.hands
  small : Count V I
  listed : ∀ H, V.mem H I ↔ Listed V R H
  union_eq : X = V.sUnion I
  reals : V.sub X (C V)
  count : Count V X
  inputs : ∀ x, V.mem x X ↔ Mentioned V R x

theorem support_exists (s : V.sub D A.Q) (l : Roster V D R) :
    ∃ I X, Support A D R I X := by
  obtain ⟨I,t⟩ := collect_hands (A := A) s
  have h := image_hands (A := A) s t
  have c := image_small t l.count
  refine ⟨I,_,t,h,c,listed_iff l t,rfl,?_,union_bound (A := A) h c,?_⟩
  · intro x hx
    obtain ⟨H,hH,a⟩ := (V.laws.union_spec _ _).mp hx
    exact ((A.handsets _).mp (h _ hH)).1 _ a
  · intro x
    exact (V.laws.union_spec _ _).trans
      (exists_congr fun H => and_congr (listed_iff l t H) Iff.rfl)

theorem Support.row_input (b : Support A D R I X)
    {i s H x : V.obj} (hi : V.mem i V.omega)
    (row : V.atPair R i (V.ordered s H)) (hx : V.mem x H) : V.mem x X :=
  (b.inputs _).mpr ⟨H,⟨i,hi,s,row⟩,hx⟩

end IU13B2.Dyadic.FixLabels

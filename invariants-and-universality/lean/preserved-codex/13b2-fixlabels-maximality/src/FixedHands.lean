import FixedDecision
/-! The internal image of the decoded range under the finite-hand
projection, obtained by Replacement with an explicit ordered-pair test. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {A : Stock V} {D R I H K q : V.obj}

def handF : Formula := ex (ordered 0 1 2)

def Hand (V : ZFCModel.{0}) (q H : V.obj) := ∃ s, q = V.ordered s H

theorem hand_spec (V : ZFCModel.{0}) (q H : V.obj) (e : ℕ → V.obj) :
    handF.holds V.mem (push H (push q e)) ↔ Hand V q H := by
  simp only [handF,Hand,holds_ex,holds_ordered V.toSets _ V.laws,push]

theorem hand_unique (a : Hand V q H) (b : Hand V q K) : H = K := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := b
  exact (ordered_inj (M := V) (u.symm.trans v)).2

def Image (V : ZFCModel.{0}) (D I : V.obj) :=
  ∀ H, V.mem H I ↔ ∃ q, V.mem q D ∧ Hand V q H

theorem collect_hands (s : V.sub D A.Q) : ∃ I, Image V D I := by
  let e := V.env D
  obtain ⟨I,h⟩ := V.laws.replacement handF e D (fun q hq => by
    obtain ⟨u,H,_,eq⟩ := split_stock A (s q hq)
    exact ⟨H,(hand_spec _ _ _ _).mpr ⟨_,eq⟩,
      fun K k => hand_unique ((hand_spec _ _ _ _).mp k) ⟨u,eq⟩⟩)
  exact ⟨I,fun H => (h H).trans
    (exists_congr fun q => and_congr Iff.rfl (hand_spec V q H e))⟩

theorem image_small (t : Image V D I) (count : Count V D) : Count V I := by
  obtain ⟨B,b⟩ := V.relate I D (V.env I)
    (fun z => Hand V (z 1) (z 0)) (by unfold Hand; int16410)
  change V.Rel I D B (fun H q => Hand V q H) at b
  exact trans (disjoint_codes b (fun H h => (t H).mp h)
    (fun _ _ _ _ _ _ u v => hand_unique u v)) count

theorem image_hands (s : V.sub D A.Q) (t : Image V D I) : V.sub I A.hands := by
  intro H h
  obtain ⟨q,hq,u,rfl⟩ := (t H).mp h
  exact ((stock_pair A _ _).mp (s _ hq)).2.1

def Listed (V : ZFCModel.{0}) (R H : V.obj) :=
  ∃ i, V.mem i V.omega ∧ ∃ s, V.atPair R i (V.ordered s H)

theorem listed_iff (l : Roster V D R) (t : Image V D I) (H : V.obj) :
    V.mem H I ↔ Listed V R H := by
  rw [t]
  constructor
  · rintro ⟨q,hq,u,rfl⟩
    obtain ⟨i,hi,a⟩ := (l.range_eq _).mp hq
    exact ⟨i,hi,u,a⟩
  · rintro ⟨i,hi,u,a⟩
    exact ⟨_,(l.range_eq _).mpr ⟨_,hi,a⟩,u,rfl⟩

end IU13B2.Dyadic.FixLabels

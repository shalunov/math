import IU13BTailName

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (M : Presentation (internalOrder o))
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)
    (B₀ : Presentation (internalOrder (tail_order (checkInclusion N h) o w)))
    {F₀ : Set (extension N h).obj} (u₀ : Generic (internalOrder (tail_order (checkInclusion N h) o w)) F₀)

open IU13B.ModelBT.Wadge.Projective.Short

def Asked {F : Set V.obj} (g : Generic (internalOrder o) F)
    (yes : Bool) (t K f U b x y : (extension N h).obj) :=
  let E := extension M g
  let e := checkInclusion N h
  let a := checkInclusion M g
  ∃ j : Inclusion (extension N h) E, (∀ z, j.j (e.j z) = a.j z) ∧
    (∀ z, E.mem z (j.j (filterObj N h)) ↔ E.mem z (filterObj M g) ∧ E.mem z (a.j Q)) ∧
    let val := fun z => interpret E (filterObj M g) (j.j z)
    E.mem (val t) (val K) ∧ E.atPair (val f) (j.j x) (j.j y) ∧
      sign yes (E.atPair (val U) (val b) (j.j x))

theorem ask_iff (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    (u : Generic (internalOrder (tail_order (checkInclusion N h) o w)) (projected (checkInclusion N h) G))
    (yes : Bool) (t K f U b x y : (extension N h).obj) :
    Ask B₀ u yes t K f U b x y ↔ Asked o c N h M g yes t K f U b x y := by
  let e := checkInclusion N h
  let E := extension M g
  have v (j : Inclusion (extension N h) E)
      (m : ∀ z, j.j (e.j z) = (checkInclusion M g).j z) :
      let val := fun z => interpret E (filterObj M g) (j.j z)
      Ask B₀ u yes t K f U b x y ↔
        E.mem (val t) (val K) ∧ E.atPair (val f) (j.j x) (j.j y) ∧
          sign yes (E.atPair (val U) (val b) (j.j x)) := by
    intro val
    obtain ⟨k,_,l,r,_⟩ := factor_iso M g e j m B₀ u
    have eq (z) : val z = k.j (u.name z) := by
      have a := (congrArg k.j (interpret_name B₀ u z)).symm.trans
        (interpret_lift k (filterObj B₀ u) ((checkInclusion B₀ u).j z))
      rw [r,l] at a
      exact a.symm
    unfold Ask
    rw [eq,eq,eq,eq,eq,←l x,←l y]
    exact and_congr (k.mem _ _).symm (and_congr (k.graph _ _ _).symm
      (sign_congr yes (k.graph _ _ _).symm))
  constructor
  · intro a
    obtain ⟨j,m,l,_⟩ := RealRun.below_compose M g N h seg
    exact ⟨j,m,l,(v j m).mp a⟩
  rintro ⟨j,m,_,z⟩
  exact (v j m).mpr z

end IU13B1.Tail

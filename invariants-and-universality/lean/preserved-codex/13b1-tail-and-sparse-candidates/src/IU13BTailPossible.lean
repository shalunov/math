import IU13BTailQuestion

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

include pr i in
theorem possible [Countable V.obj] (yes : Bool) (t K f U b x y : (extension N h).obj) :
    Can (extension N h) yes B₀.carrier B₀.edges t K f U b x y ↔
      ∃ G, ∃ g : Generic (internalOrder o) G,
        Z = segment V G Q ∧ Asked o c N h M g yes t K f U b x y := by
  have := extension_countable N h
  rw [can_iff B₀]
  constructor
  · rintro ⟨F,u,l⟩
    obtain ⟨G,g,seg,rfl⟩ := reverse o pr i c h (checkInclusion N h) w u
    exact ⟨G,g,seg,(ask_iff o c N h M w B₀ g seg u _ _ _ _ _ _ _ _).mp l⟩
  rintro ⟨G,g,seg,l⟩
  have u := quotient_generic o pr i c N h g seg w
  exact ⟨_,u,(ask_iff o c N h M w B₀ g seg u _ _ _ _ _ _ _ _).mpr l⟩

open IU13B.ModelBT.Wadge.Projective.Short

def AtFull (s : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (cut : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
    (yes : Bool) (t K f U b x y : (s.world g).obj) :=
  let o := cut_order s.it.orderOn cut
  let m := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  let c : Cut V J a Q := fun _ => ⟨fun z =>
    ⟨cut_inside s.left cut (m.1 _ i) _ z,((s.left _).mp z).2⟩,fun z =>
      (s.left _).mpr ⟨((cut _).mp z.1).1,z.2⟩⟩
  ∃ F, ∃ u : Generic (internalOrder s.it.orderOn) F, segment V G Q = segment V F Q ∧
    Asked o c s.site (s.before g) (Cross.graph o) (segment_generic s.it d₀ cut u) yes t K f U b x y

theorem at_full [Countable V.obj] (s : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s.it.orderOn) G)
    (cut : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
    {Y : (s.world g).obj} (v : Carrier (checkInclusion s.site (s.before g)) J a (segment V G Q) Y)
    (yes : Bool) (t K f U b x y : (s.world g).obj) :
    let B := Cross.graph (tail_order _ (cut_order s.it.orderOn cut) v)
    Can (s.world g) yes B.carrier B.edges t K f U b x y ↔
      AtFull s g cut d₀ i yes t K f U b x y := by
  intro B
  let o := cut_order s.it.orderOn cut
  have m := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have c : Cut V J a Q := fun _ => ⟨fun z =>
    ⟨cut_inside s.left cut (m.1 _ i) _ z,((s.left _).mp z).2⟩,fun z =>
      (s.left _).mpr ⟨((cut _).mp z.1).1,z.2⟩⟩
  rw [possible o (cut_projection s.it m cut) s.here c s.site (s.before g) (Cross.graph o) v B]
  constructor
  · rintro ⟨H,h,z,q⟩
    obtain ⟨F,u,rfl⟩ := enlarge_filter s.it d₀ cut h
    exact ⟨F,u,z.trans (segment_twice s.left cut (m.1 _ i)),q⟩
  rintro ⟨F,u,l,q⟩
  exact ⟨_,segment_generic s.it d₀ cut u,l.trans (segment_twice s.left cut (m.1 _ i)).symm,q⟩

end IU13B1.Tail

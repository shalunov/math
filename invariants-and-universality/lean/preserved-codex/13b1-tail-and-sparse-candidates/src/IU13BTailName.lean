import IU13BTailStream
import IU13BTailIso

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

theorem name_tie (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    (u : Generic (internalOrder (tail_order (checkInclusion N h) o w)) (projected (checkInclusion N h) G)) :
    let e := checkInclusion N h
    ∃ k : Inclusion (extension B₀ u) (extension M g), Function.Surjective k.j ∧
      (∀ x, k.j (check B₀ u (e.j x)) = check M g x) ∧
      ∀ y, k.j (u.name (e.j y)) = g.name y := by
  intro e
  obtain ⟨j,c,_,_⟩ := RealRun.below_compose M g N h seg
  obtain ⟨k,s,l,_,v⟩ := factor_iso M g e j c B₀ u
  refine ⟨k,s,fun x => (l _).trans (c x),?_⟩
  intro y
  exact (congrArg k.j (interpret_name B₀ u (e.j y))).symm.trans (v y)

include M B₀ in
theorem tie_below (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    (u : Generic (internalOrder (tail_order (checkInclusion N h) o w)) (projected (checkInclusion N h) G))
    {r : (extension N h).obj} (hp : p ∈ G) :
    let e := checkInclusion N h
    ∃ p' ∈ G, Refines (internalOrder o) p' p ∧
      ∃ τ, ∀ {F}, ∀ z : Generic (internalOrder (tail_order e o w)) F,
        e.j p' ∈ F → z.name r = z.name (e.j τ) := by
  intro e
  obtain ⟨k,_,_,l⟩ := name_tie o c N h M w B₀ g seg u
  obtain ⟨τ,x⟩ := as_name g (k.j (u.name r))
  have y := k.inj _ _ (x.symm.trans (l τ).symm)
  obtain ⟨_,⟨q,d,rfl⟩,j⟩ := (u.truth (push r ((extension N h).env (e.j τ))) (.eq 0 1)).mp y
  obtain ⟨p',b,a',r'⟩ := g.directed _ hp _ d
  refine ⟨p',b,a',τ,?_⟩
  intro F z m
  have v := u.valid _ (show e.j q ∈ projected e G from ⟨q,d,rfl⟩)
  have v' := z.weaker _ m _ ⟨z.valid _ m,v,(e.graph _ _ _).mpr r'.2.2⟩
  exact (z.truth (push r ((extension N h).env (e.j τ))) (.eq 0 1)).mpr ⟨_,v',j⟩

end IU13B1.Tail

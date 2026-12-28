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


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)

include pr i seg g h
/-- Actual quotient over the fixed prefix, with every original
name evaluated in the iterated extension. -/
theorem quotient_extension (M : Presentation (internalOrder o))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ x, j.j ((checkInclusion N h).j x) = (checkInclusion M g).j x) :
    let e := checkInclusion N h
    let F := projected e G
    ∃ X, ∃ b : Carrier e P a Z X,
      let L' := tail_order e o b
      let B := Cross.graph L'
      ∃ t : Generic (internalOrder L') F,
      ∃ f : Inclusion (extension B t) (extension M g),
        Function.Surjective f.j ∧
        (∀ x, f.j ((checkInclusion B t).j x) = j.j x) ∧
        f.j (filterObj B t) = filterObj M g ∧
        ∀ x, f.j (interpret (extension B t) (filterObj B t) ((checkInclusion B t).j (e.j x))) = g.name x := by
  intro e F
  have vis : Visible e (filterObj N h) Z := filter_mem N h
  obtain ⟨X,b⟩ := quotient_set e P Q a vis (fun _ m => h.valid _ m)
  have u := quotient_generic o pr i c N h g seg b
  exact ⟨X,b,u,factor_iso M g e j k (Cross.graph _) u⟩

end IU13B1.Tail

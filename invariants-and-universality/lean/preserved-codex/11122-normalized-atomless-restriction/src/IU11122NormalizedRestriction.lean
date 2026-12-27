import IU11122DivisionAdd

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- The normalizer is a single ground graph with values in the
internal set of cuts. Its input is the restricted measure graph. -/
theorem restriction_quotient_graph (law : ResidualLaw V S c η B R g) :
    ∃ T h, (∀ u, V.mem u T ↔ Cut V.toSets u) ∧ V.Map h c T ∧
      ∀ a, V.mem a c → CutDivision V (V.app η R) (V.app g a) (V.app h a) := by
  obtain ⟨T,cuts,mg⟩ := law.graph
  obtain ⟨r,rel⟩ := V.relate c T (push g (V.env (V.app η R))) (fun s =>
    ∃ x, V.atPair (s 2) (s 0) x ∧ CutDivision V (s 3) x (s 1))
    (by repeat' first | apply dCutDivision | apply D.atPair | apply D.both | apply D.some)
  change V.Rel c T r (fun a u =>
    ∃ x, V.atPair g a x ∧ CutDivision V (V.app η R) x u) at rel
  obtain ⟨h,mh,sel⟩ := select rel (by
    intro a ma
    obtain ⟨u,div⟩ := division_set (V := V) (V.app η R) (V.app g a)
    exact ⟨u,(cuts u).mpr (division_cut (law.cut a ma) (law.bound a ma) div),
      _,(mg.2 _ ma).2,div⟩)
  refine ⟨T,h,cuts,mh,fun a ma => ?_⟩
  obtain ⟨x,ax,div⟩ := sel a ma
  rw [map_at mg ax]
  exact div

/-- Normalization on the original carrier and sigma algebra, with the
literal quotient and agreement of null events on the restricted part. -/
theorem positive_restriction (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η)
    (law : ResidualLaw V S c η B R g) (ne : V.app η R ≠ V.empty) :
    ∃ h, Probability V.toSets S c h ∧ Atomless V.toSets S h ∧
      ∀ a, V.mem a c → CutDivision V (V.app η R) (V.app g a) (V.app h a) ∧
        (V.app h a = V.empty ↔ V.app g a = V.empty) := by
  obtain ⟨T,h,cuts,mh,div⟩ := restriction_quotient_graph law
  have cm := pr.2.2.1 _ law.rest
  have ch (a) (ma : V.mem a c) := (cuts _).mp (mh.2 _ ma).1
  have zero (a) (ma : V.mem a c) := division_empty_iff cm (law.cut a ma) (div a ma)
  refine ⟨h,⟨pr.1,⟨T,mh⟩,ch,?_,?_,?_,?_⟩,?_,fun a ma => ⟨div a ma,zero a ma⟩⟩
  · have em : V.mem V.empty c := pr.1.2.2.1 _ _ _ law.rest law.rest
      (fun y => iff_of_false (V.laws.empty_spec _) (fun k => k.2 k.1))
    exact (zero _ em).mpr law.empty
  · have whole := div S pr.1.2.1
    rw [law.total] at whole
    exact division_unit cm ne whole
  · intro a b t ma mb dis un
    obtain ⟨u,mu,hu⟩ := prefix_event_pair pr.1 ma mb
    have mt : V.mem t c := (show u = t from V.laws.ext _ _ fun y =>
      (hu y).trans (un y).symm) ▸ mu
    exact division_add cm (law.cut a ma) (law.cut b mb) (law.cut t mt)
      (ch a ma) (ch b mb) (div a ma) (div b mb) (div t mt) (law.add a b t ma mb dis un)
  · intro f a mf inc un
    have ma := pr.1.2.2.2 f a mf un
    exact division_continuous (g := g) (f := f) (h := h) (div a ma)
      (fun n mn => div _ (mf.2 _ mn).1) (law.cont f a mf inc un)
  intro z sz
  exact (zero _ (signed_singleton hs rc sz)).mpr (law.single z sz)

/-- Remove exactly the countable point masses of η. A zero residual
mass makes the restricted measure identically zero. Otherwise the
quotient is an atomless probability on this very S and c. -/
theorem atomless_restriction (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) :
    ∃ B R g, ResidualLaw V S c η B R g ∧
      ((V.app η R = V.empty ∧ ∀ a, V.mem a c → V.app g a = V.empty) ∨
       (V.app η R ≠ V.empty ∧ ∃ h, Probability V.toSets S c h ∧ Atomless V.toSets S h ∧
         ∀ a, V.mem a c → CutDivision V (V.app η R) (V.app g a) (V.app h a) ∧
           (V.app h a = V.empty ↔ V.app g a = V.empty))) := by
  obtain ⟨B,R,g,law⟩ := residual_measure hs rc pr
  refine ⟨B,R,g,law,?_⟩
  by_cases zero : V.app η R = V.empty
  · exact .inl ⟨zero,law.zero zero⟩
  exact .inr ⟨zero,positive_restriction hs rc pr law zero⟩

end
end IU11122

import IU1772CeilingBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def Criterion (P : InternalForcing M) (G : Set P.Conditions) (χ : ZFSet.{u}) :=
  let Np := extension P G
  ∃ Y, Pow Np (prod χ χ) Y ∧ Indexed Np (valid Np χ Y) ∧
    (∀ z ∈ valid Np χ Y, ∃ A ∈ M, ClosedNames P.carrier A ∧
      ∃ σ ∈ A, Point Np χ z (val P G σ)) ∧
    (∀ x, x ∈ sectionH Np χ ↔ ∃ z ∈ valid Np χ Y, Point Np χ z x) ∧
    IsFunc (valid Np χ Y) (sectionH Np χ) (decoding Np χ Y) ∧
    (∀ x ∈ sectionH Np χ, ∃ z ∈ valid Np χ Y, pair z x ∈ decoding Np χ Y) ∧
    (CheckFormula.Replace Np (Point Np χ) ↔ sectionH Np χ ∈ Np) ∧
    (Bound Np χ Y ↔ sectionH Np χ ∈ Np) ∧
    (NameBound P G χ Y ↔ sectionH Np χ ∈ Np) ∧
    (NameBound P G χ Y ↔ ∃ a : Code P, a.get G = sectionH Np χ) ∧
    (sectionH Np χ ∈ Np → decoding Np χ Y ∈ Np ∧ Indexed Np (sectionH Np χ) ∧
      Tables Np (sectionH Np χ))

theorem criterion (W : Space M) (H : Hyp M D L) (B : GroundZF M)
    {G : Set P.Conditions} (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (up : PowerStep M (extension P G))
    (idx : Indexed M χ) (oc : OrdinalSet χ)
    (all : ∀ U, Indexed (extension P G) U → Tables (extension P G) U) :
    Criterion P G χ := by
  have V₀ := generic_space B gen
  have cm := (tr idx).1
  obtain ⟨Y,q⟩ := V₀.power (V₀.prod cm cm)
  have i := Indexed.sub V₀ (coded_index W H V₀ tr up idx q) (valid_mem V₀ cm q.1)
    (fun _ h => (mem_sep.mp h).1)
  have v := decoding_onto V₀ cm oc q
  have h := bound_iff V₀ cm oc q
  refine ⟨Y,q,i,fun _ m => individual_names B m,fun _ => values V₀ cm oc q,v.1,v.2,
    replacement_iff V₀ cm oc q,h,(ground_bound_iff B gen).trans h,
    bound_name_iff B gen cm oc q,?_⟩
  intro m
  obtain ⟨dm,j⟩ := decoded_index V₀ cm oc q i m
  exact ⟨dm,j,all _ j⟩

theorem above_parameters (W : Space M) (H : Hyp M D L) (B : GroundZF M)
    {G : Set P.Conditions} (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (up : PowerStep M (extension P G))
    (ip : Indexed M P.carrier) (om : O ∈ M) (o : Digits O) (ol : O ⊆ L)
    (tl : t ∈ L) (nt : n ∈ t) (tu : Transitive U)
    (size : HasIndex M (extension P G) U) :
    ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ SmallIn M χ P.carrier ∧
      Stable (extension P G) χ ∧ SmallIn (extension P G) χ U ∧
      U ∈ sectionH (extension P G) χ ∧ Criterion P G χ := by
  obtain ⟨um,X,ix,l⟩ := size
  obtain ⟨s,sm,ls,is',sq,χ,cm,sc,ic,rc,hp,b,bχ,ob,x⟩ :=
    high_base W H om o ol ip ix
  have lc := ic.1.1.1 _ sc.1 _ ls
  have r := regular_lift B W gen cm rc (ic.1.1.1 _ lc _ tl) nt ip hp
  have h := stable W H B gen tr up om o (fun _ k => is'.1.1.1 _ ls _ (ol k)) sm is' sq cm sc ic r
  have V₀ := generic_space B gen
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  have su : SmallIn (extension P G) χ U :=
    ⟨b,bχ,ob,compose_injections V₀ um (sub ix.1) (sub (W.down cm bχ)) l (lift_injection sub x)⟩
  have cu := h.2.2.2.1 _ um (fun _ k => (section_iff V₀).mpr ⟨U,um,tu,k,su⟩) su
  exact ⟨χ,cm,lc,rc,hp,h,su,cu,criterion W H B gen tr up (self_index W cm ic) ic.1.1
    (fun _ idx => uniform_tables V₀ (sub om) o idx)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end

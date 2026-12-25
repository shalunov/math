import IUPrinted15123ActualMixedNonemptyPowerProfileDecomposition
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {G H P : Type u} [AlgebraOf σ G] [AlgebraOf σ H] [AlgebraOf σ P]

theorem residual_self : IsResidualOf σ G G := by
  let e : Hom σ G (PUnit.{u+1}→G) :=
    { toFun := fun g _=>g,preserves := fun _ _=>rfl }
  exact ⟨PUnit.{u+1},⟨PUnit.unit⟩,e,fun _ _ h=>congrFun h PUnit.unit⟩

theorem residual_trans (hGH : IsResidualOf σ H G) (hHP : IsResidualOf σ P H) :
    IsResidualOf σ P G := by
  obtain ⟨I,hI,f,hf⟩ := hGH
  obtain ⟨J,hJ,e,he⟩ := hHP
  let F : Hom σ G (I × J → P) :=
    { toFun := fun a z=>e.toFun (f.toFun a z.1) z.2
      preserves := by
        intro o a
        funext z
        change e.toFun (f.toFun (AlgebraOf.eval (σ:=σ) o a) z.1) z.2 =
          AlgebraOf.eval (σ:=σ) o (fun i=>e.toFun (f.toFun (a i) z.1) z.2)
        rw [congrFun (f.preserves o a) z.1]
        exact congrFun (e.preserves o (fun i=>f.toFun (a i) z.1)) z.2 }
  refine ⟨I×J,⟨(Classical.choice hI,Classical.choice hJ)⟩,F,?_⟩
  intro a b h
  apply hf
  funext i
  apply he
  funext j
  exact congrFun h (i,j)

theorem residual_restrict (f : Hom σ G H) (hf : Function.Injective f.toFun)
    (hH : IsResidualOf σ P H) : IsResidualOf σ P G := by
  obtain ⟨I,hI,e,he⟩ := hH
  exact ⟨I,hI,BooleanPower.compose e f,he.comp hf⟩

/-- Keep one genuinely separating coordinate for each unequal pair, plus
one genuine coordinate even for a singleton. This is finite *nonempty*
power descent exactly as printed, not passage to the empty product. -/
theorem finiteResidual_has_finiteNonemptyPower [Finite G] (h : IsResidualOf σ H G) :
    ∃ (I : Type u) (_ : Nonempty I) (_ : Finite I)
      (e : Hom σ G (I→H)), Function.Injective e.toFun := by
  obtain ⟨D,hD,f,hf⟩ := h
  have hSep (a : {p : G×G // p.1≠p.2}) : ∃ d, f.toFun a.val.1 d ≠ f.toFun a.val.2 d := by
    by_contra hNo
    apply a.property
    apply hf
    funext d
    by_contra hd
    exact hNo ⟨d,hd⟩
  let I := Option {p : G×G // p.1≠p.2}
  let c : I → D := fun
    | none => Classical.choice hD
    | some a => Classical.choose (hSep a)
  let e : Hom σ G (I→H) :=
    { toFun := fun g i=>f.toFun g (c i)
      preserves := fun o a=>funext fun i=>congrFun (f.preserves o a) (c i) }
  refine ⟨I,⟨none⟩,inferInstance,e,?_⟩
  intro a b he
  by_contra hn
  let p : {p : G×G // p.1≠p.2} := ⟨(a,b),hn⟩
  exact (Classical.choose_spec (hSep p)) (congrFun he (some p))

variable {m : ℕ} (A : Fin m→Type u) [∀ i, AlgebraOf σ (A i)] [∀ i, Finite (A i)]

instance (S : Finset (Fin m)) : Finite (ProductProfile A S) :=
  inferInstanceAs (Finite ((i : S)→A i.val))

/-- Use the real finite nonempty projection comparison, not a total order
of profile sizes. The factor family is a parameter of the actual order. -/
def OrderedProfile {σ : Signature.{v}} (_A : Fin m→Type u) := Profile m

instance : Finite (OrderedProfile (σ:=σ) A) := inferInstanceAs (Finite (Profile m))

def ProfileProduct (S : OrderedProfile (σ:=σ) A) := ProductProfile A S.val

instance (S : OrderedProfile (σ:=σ) A) : AlgebraOf σ (ProfileProduct (σ:=σ) A S) :=
  inferInstanceAs (AlgebraOf σ (ProductProfile A S.val))

instance (S : OrderedProfile (σ:=σ) A) : Finite (ProfileProduct (σ:=σ) A S) :=
  inferInstanceAs (Finite (ProductProfile A S.val))

def ProfileDominates (S U : OrderedProfile (σ:=σ) A) : Prop :=
  ∃ (I : Type u) (_ : Nonempty I) (_ : Finite I)
    (e : Hom σ (ProfileProduct (σ:=σ) A S) (I→ProfileProduct (σ:=σ) A U)), Function.Injective e.toFun

theorem profileDominates_iff_residual (S U : OrderedProfile (σ:=σ) A) :
    ProfileDominates (σ:=σ) A S U ↔ IsResidualOf σ (ProfileProduct (σ:=σ) A U) (ProfileProduct (σ:=σ) A S) := by
  constructor
  · rintro ⟨I,hI,_,e,he⟩
    exact ⟨I,hI,e,he⟩
  · exact finiteResidual_has_finiteNonemptyPower

instance : Preorder (OrderedProfile (σ:=σ) A) where
  le := ProfileDominates (σ:=σ) A
  le_refl S := (profileDominates_iff_residual (σ:=σ) A S S).mpr residual_self
  le_trans S U W hSU hUW := (profileDominates_iff_residual (σ:=σ) A S W).mpr
    (residual_trans ((profileDominates_iff_residual (σ:=σ) A S U).mp hSU)
      ((profileDominates_iff_residual (σ:=σ) A U W).mp hUW))

abbrev ProfileClasses := Antisymmetrization (OrderedProfile (σ:=σ) A) (· ≤ ·)

abbrev MaximalProfileClasses := {p : ProfileClasses (σ:=σ) A // IsMax p}

def profileClass (S : OrderedProfile (σ:=σ) A) : ProfileClasses (σ:=σ) A :=
  toAntisymmetrization (· ≤ ·) S

def profileRepresentative (q : ProfileClasses (σ:=σ) A) : OrderedProfile (σ:=σ) A :=
  ofAntisymmetrization (· ≤ ·) q

theorem profileClass_rep (q : ProfileClasses (σ:=σ) A) :
    profileClass (σ:=σ) A (profileRepresentative (σ:=σ) A q) = q :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q

theorem profileClass_le_iff (S U : OrderedProfile (σ:=σ) A) :
    profileClass (σ:=σ) A S ≤ profileClass (σ:=σ) A U ↔ ProfileDominates (σ:=σ) A S U :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem everyProfile_below_maximal_class (S : OrderedProfile (σ:=σ) A) :
    ∃ U : MaximalProfileClasses (σ:=σ) A, profileClass (σ:=σ) A S ≤ U.val := by
  let _ : Finite (ProfileClasses (σ:=σ) A) := by
    apply Finite.of_surjective (profileClass (σ:=σ) A)
    intro q
    exact ⟨profileRepresentative (σ:=σ) A q,profileClass_rep (σ:=σ) A q⟩
  let _ := Fintype.ofFinite (ProfileClasses (σ:=σ) A)
  obtain ⟨q,hq,hMax⟩ := (Finset.univ : Finset (ProfileClasses (σ:=σ) A)).exists_le_maximal
    (Finset.mem_univ (profileClass (σ:=σ) A S))
  exact ⟨⟨q,fun _ hle=>hMax.2 (Finset.mem_univ _) hle⟩,hq⟩

theorem maximal_profile_not_shared (p q : MaximalProfileClasses (σ:=σ) A)
    (U : OrderedProfile (σ:=σ) A)
    (hp : p.val ≤ profileClass (σ:=σ) A U) (hq : q.val ≤ profileClass (σ:=σ) A U) : p=q := by
  apply Subtype.ext
  exact (le_antisymm hp (p.property hp)).trans (le_antisymm hq (q.property hq)).symm

end
end InvariantsUniversality.ResidualDetector.MixedProfiles

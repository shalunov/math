import IUPrinted15121ActualResidualOrdinaryHostCosts

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v w
noncomputable section

variable {σ : Signature.{v}}

def dependentProductAlgebra {D : Type w} (M : D → Type u) [∀ d, AlgebraOf σ (M d)] :
    AlgebraOf σ ((d : D) → M d) where
  eval o a d := AlgebraOf.eval (σ:=σ) o (fun i=>a i d)

variable {m : ℕ} (A : Fin m → Type u) [∀ i, AlgebraOf σ (A i)]

/-- Exactly the given mixed power; the proof of its nonempty coordinate
set resides in the class predicate, not in this carrier wrapper. -/
def MixedPower {D : Type u} (p : D → Fin m) : Type u := (j : D) → A (p j)

instance {D : Type u} (p : D→Fin m) : AlgebraOf σ (MixedPower A p) :=
  dependentProductAlgebra (σ:=σ) (fun j=>A (p j))

def ProductProfile (S : Finset (Fin m)) : Type u := (i : S) → A i.val

instance (S : Finset (Fin m)) : AlgebraOf σ (ProductProfile A S) :=
  dependentProductAlgebra (σ:=σ) (fun i : S=>A i.val)

abbrev Profile (m : ℕ) := {S : Finset (Fin m) // S.Nonempty}

def IsMixedResidual (G : Type u) [AlgebraOf σ G] : Prop :=
  ∃ (D : Type u) (_ : Nonempty D) (p : D→Fin m)
    (e : Hom σ G (MixedPower A p)), Function.Injective e.toFun

private theorem transport_eval {i j : Fin m} (e : i=j) (o : σ.Op)
    (a : Fin (σ.arity o) → A i) :
    cast (congrArg A e) (AlgebraOf.eval (σ:=σ) o a) =
      AlgebraOf.eval (σ:=σ) o (fun k=>cast (congrArg A e) (a k)) := by
  cases e
  rfl

variable {D : Type u} (p : D→Fin m) (S : Finset (Fin m))

private def usedCoord (h : ∀ s : S, ∃ j, p j=s.val) (j : D) (s : S) : D :=
  if p j=s.val then j else Classical.choose (h s)

private theorem usedCoord_read (h : ∀ s : S, ∃ j, p j=s.val) (j : D) (s : S) :
    p (usedCoord p S h j s)=s.val := by
  by_cases e : p j=s.val
  · rw [usedCoord,ite_eq_left e]
    exact e
  · rw [usedCoord,ite_eq_right e]
    exact Classical.choose_spec (h s)

/-- A coordinate-only embedding, valid with nullary operations and even
without a designated common base point. All fillers are actual coordinates
of the given mixed-power argument. -/
def mixedPowerToProfilePower (h : ∀ s : S, ∃ j, p j=s.val) :
    Hom σ (MixedPower A p) (D→ProductProfile A S) where
  toFun x j s := cast (congrArg A (usedCoord_read p S h j s)) (x (usedCoord p S h j s))
  preserves o a := by
    funext j s
    exact transport_eval (σ:=σ) A (usedCoord_read p S h j s) o (fun k=>a k (usedCoord p S h j s))

theorem mixedPowerToProfilePower_injective (hp : ∀ j,p j∈S)
    (h : ∀ s : S, ∃ j, p j=s.val) :
    Function.Injective (mixedPowerToProfilePower (σ:=σ) A p S h).toFun := by
  intro x y he
  funext j
  have hCoord : usedCoord p S h j ⟨p j,hp j⟩ = j := by
    rw [usedCoord,ite_eq_left rfl]
  have hDiag (a : MixedPower A p) (j' : D) (hj' : j' = j) (e : p j' = p j) :
      cast (congrArg A e) (a j') = a j := by
    subst j'
    rfl
  have hx : (mixedPowerToProfilePower (σ:=σ) A p S h).toFun x j ⟨p j,hp j⟩ = x j :=
    hDiag x _ hCoord (usedCoord_read p S h j ⟨p j,hp j⟩)
  have hy : (mixedPowerToProfilePower (σ:=σ) A p S h).toFun y j ⟨p j,hp j⟩ = y j :=
    hDiag y _ hCoord (usedCoord_read p S h j ⟨p j,hp j⟩)
  exact hx.symm.trans ((congrFun (congrFun he j) ⟨p j,hp j⟩).trans hy)

def profilePowerToMixedPower :
    Hom σ (D→ProductProfile A S)
      (MixedPower A (fun z : D × (↑S : Type) => z.2.val)) where
  toFun a z := a z.1 z.2
  preserves _ _ := rfl

theorem profilePowerToMixedPower_injective :
    Function.Injective (profilePowerToMixedPower (σ:=σ) (D:=D) A S).toFun := by
  intro x y h
  funext d s
  exact congrFun h (d,s)

variable {G : Type u} [AlgebraOf σ G]

theorem isMixedResidual_iff_some_profile :
    IsMixedResidual (σ:=σ) A G ↔ ∃ S : Profile m, IsResidualOf σ (ProductProfile A S.val) G := by
  constructor
  · rintro ⟨D,hD,p,e,he⟩
    let s : Finset (Fin m) := Finset.univ.filter (fun i => ∃ j, p j = i)
    have hp : ∀ j,p j∈s := fun j=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩
    have hPick : ∀ i : s,∃ j,p j=i.val := fun i=>by
      obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp i.property
      exact ⟨j,hj⟩
    let f := mixedPowerToProfilePower (σ:=σ) A p s hPick
    refine ⟨⟨s,⟨p (Classical.choice hD),hp _⟩⟩,D,hD,BooleanPower.compose f e,?_⟩
    exact (mixedPowerToProfilePower_injective (σ:=σ) A p s hp hPick).comp he
  · rintro ⟨S,D,hD,e,he⟩
    let f := profilePowerToMixedPower (σ:=σ) (D:=D) A S.val
    have hNonempty : Nonempty (D × (↑S.val : Type)) := by
      obtain ⟨i,hi⟩ := S.property
      exact ⟨(Classical.choice hD,⟨i,hi⟩)⟩
    exact ⟨D × (↑S.val : Type),hNonempty,_,BooleanPower.compose f e,
      (profilePowerToMixedPower_injective (σ:=σ) (D:=D) A S.val).comp he⟩

end
end InvariantsUniversality.ResidualDetector.MixedProfiles

module
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
open scoped Classical Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

def countablyInfiniteNatEquiv (X : Type) [Countable X] [Infinite X] : X ≃ ℕ :=
  Classical.choice (Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 X).trans Cardinal.mk_nat.symm))

def regularCopiesSpace (G : Type) [Group G] [Countable G] : G × ℕ ≃ ℕ :=
  countablyInfiniteNatEquiv (G × ℕ)

def regularCopies (G : Type) [Group G] [Countable G] : G →* Equiv.Perm ℕ where
  toFun g := (regularCopiesSpace G).permCongr (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl ℕ))
  map_one' := by ext n; simp
  map_mul' a b := by
    ext n
    cases h : (regularCopiesSpace G).symm n
    simp [h,mul_assoc]

theorem regularCopies_on {G : Type} [Group G] [Countable G] (g x : G) (n : ℕ) :
    regularCopies G g (regularCopiesSpace G (x,n)) = regularCopiesSpace G (g*x,n) := by
  simp [regularCopies]

theorem regularCopies_injective (G : Type) [Group G] [Countable G] :
    Function.Injective (regularCopies G) := by
  intro x y h
  have hh := congrArg (fun (p : Equiv.Perm ℕ) => p (regularCopiesSpace G (1,0))) h
  rw [regularCopies_on,regularCopies_on,mul_one,mul_one] at hh
  exact congrArg Prod.fst ((regularCopiesSpace G).injective hh)

@[instance_reducible] def restrictedOrbit {A B : Type} [Group A] [Group B] (f : A →* B) :=
  letI : MulAction A B := MulAction.compHom B f
  MulAction.orbitRel A B

theorem restrictedOrbit_sound {A B : Type} [Group A] [Group B] (f : A →* B) (a : A) (x : B) :
    (Quotient.mk'' (f a*x) : Quotient (restrictedOrbit f)) = Quotient.mk'' x :=
  Quotient.sound ⟨a,rfl⟩

def restrictedOrbitSection {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) : A × Quotient (restrictedOrbit f) ≃ B :=
  Equiv.ofBijective (fun (a,q) => f a * q.out) (by
    constructor
    · rintro ⟨a,Q⟩ ⟨b,R⟩ h
      have hQr : Q = R := by
        have h' := congrArg (fun x : B => (Quotient.mk'' x : Quotient (restrictedOrbit f))) h
        change Quotient.mk'' (f a * Q.out) = Quotient.mk'' (f b * R.out) at h'
        rwa [restrictedOrbit_sound,restrictedOrbit_sound,Quotient.out_eq',Quotient.out_eq'] at h'
      subst R
      exact Prod.ext (hf (mul_right_cancel h)) rfl
    · intro x
      let Q : Quotient (restrictedOrbit f) := Quotient.mk'' x
      have hrel : restrictedOrbit f x Q.out := Quotient.exact (Quotient.out_eq' Q).symm
      obtain ⟨a,ha⟩ := hrel
      exact ⟨(a,Q),ha⟩)

theorem restrictedOrbitSection_apply {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) (a : A) (Q : Quotient (restrictedOrbit f)) :
    restrictedOrbitSection f hf (a,Q) = f a * Q.out := rfl

def restrictedCopiesEquiv {A B : Type} [Group A] [Group B] [Countable B] (f : A →* B)
    (hf : Function.Injective f) : A × ℕ ≃ B × ℕ :=
  let Q := Quotient (restrictedOrbit f)
  letI : Nonempty Q := ⟨Quotient.mk'' 1⟩
  let e := countablyInfiniteNatEquiv (Q × ℕ)
  (Equiv.prodCongr (Equiv.refl A) e.symm).trans
    ((Equiv.prodAssoc A Q ℕ).symm.trans (Equiv.prodCongr (restrictedOrbitSection f hf) (Equiv.refl ℕ)))

theorem restrictedCopiesEquiv_smul {A B : Type} [Group A] [Group B] [Countable B] (f : A →* B)
    (hf : Function.Injective f) (a x : A) (n : ℕ) :
    restrictedCopiesEquiv f hf (a*x,n) =
      (f a * (restrictedCopiesEquiv f hf (x,n)).1,(restrictedCopiesEquiv f hf (x,n)).2) := by
  simp [restrictedCopiesEquiv,restrictedOrbitSection_apply,mul_assoc]

def regularCopiesCorrection {A B : Type} [Group A] [Group B] [Countable A] [Countable B]
    (f : A →* B) (hf : Function.Injective f) : Equiv.Perm ℕ :=
  ((regularCopiesSpace B).symm.trans (restrictedCopiesEquiv f hf).symm).trans
    (regularCopiesSpace A)

theorem regularCopiesCorrection_align {A B : Type} [Group A] [Group B] [Countable A] [Countable B]
    (f : A →* B) (hf : Function.Injective f) (a : A) :
    regularCopiesCorrection f hf * regularCopies B (f a) * (regularCopiesCorrection f hf)⁻¹ =
      regularCopies A a := by
  let e := restrictedCopiesEquiv f hf
  let p := regularCopiesCorrection f hf
  have h (x : A) (n : ℕ) :
      p (regularCopiesSpace B (e (x,n))) = regularCopiesSpace A (x,n) := by
    simp [p,e,regularCopiesCorrection]
  apply (mul_inv_eq_iff_eq_mul).mpr
  ext k
  obtain ⟨⟨x,n⟩,rfl⟩ := ((e.trans (regularCopiesSpace B)).surjective k)
  change p (regularCopies B (f a) (regularCopiesSpace B (e (x,n)))) =
    regularCopies A a (p (regularCopiesSpace B (e (x,n))))
  rw [h,regularCopies_on,regularCopies_on,← restrictedCopiesEquiv_smul f hf,h]

#print axioms regularCopiesCorrection_align
end
end IU.Root.Ch17.JointGroups

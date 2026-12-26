module
public import IU157Witnesses
public import IU157Classes

/-! Failure of a threshold law gives a strong external obstruction. The
published zero-run and characteristic-three constructions already work
for any linear order, so they apply directly to the finite diagrams here. -/
@[expose] public section
open FirstOrder FirstOrder.Language
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

private theorem group_power {E : Set (GroupWord × GroupWord)} {G : Type u} [Group G]
    (h : GroupModels E G) (X : Type u) : GroupModels E (X → G) := by
  intro e he v
  funext i
  let m := Pi.evalMonoidHom (fun _ : X => G) i
  change m (e.1.eval v) = m (e.2.eval v)
  rw [GroupWord.eval_map, GroupWord.eval_map]
  exact h e he _

theorem group_forward {E : Set (GroupWord × GroupWord)} (h : ¬ GroupLaw.{u} E) :
    External (LHom.id groupLang.{u}) (groups E) allGroups := by
  unfold GroupLaw at h
  push Not at h
  obtain ⟨G,inst,hG,a,b,t,hne⟩ := h
  by_cases he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1
  · obtain ⟨p,hq,hp⟩ := group_cube_tests.{u}
    refine ⟨13,p,hq,?_,?_⟩
    · intro k f
      let M := Cube.Element F3.{u} f
      have hM : GroupModels E M := GroupThree.transfer he a b t hne hG
        Cube.Element.repeated_mathlib Cube.Element.power_three
      refine ⟨M,groupStr M,⟨groupStr M,⟨inferInstance,hM,rfl⟩,rfl⟩,
        Cube.Element.tuple f F3.{u},?_⟩
      rw [(hp M).1,(hp M).2]
      exact Cube.Element.realize f F3.{u}
    · intro M s hM
      obtain ⟨g,rfl⟩ := hM
      rw [(hp M).1,(hp M).2]
      exact Cube.Element.exclusion M
  · push Not at he
    obtain ⟨q,w,hw⟩ := he
    obtain ⟨p,hq,hp⟩ := conj_tests.{u}
    refine ⟨5,p,hq,?_,?_⟩
    · intro k f
      let M := Run f → G
      refine ⟨M,groupStr M,⟨groupStr M,⟨inferInstance,group_power hG (Run f),rfl⟩,rfl⟩,
        Conjugation.tuple f q w,?_⟩
      rw [(hp M).1,(hp M).2]
      exact Conjugation.realize f q w hw
    · intro M s hM
      obtain ⟨g,rfl⟩ := hM
      rw [(hp M).1,(hp M).2]
      exact Conjugation.exclusion M

variable {K : Type u} [Field K]

theorem lie_reduct (K M : Type u) [Field K] [LieRing M] [LieAlgebra K M] :
    @LHom.reduct _ _ (lieRed K) M (addStr (fun x y : M => ⁅x,y⁆) (fun k : K => (k • ·))) =
      lieStr M := by
  apply Structure.ext
  · funext n g
    change AddFn PEmpty n at g
    cases g with
    | smul k => exact k.elim
    | _ => rfl
  · funext n r
    exact PEmpty.elim r

theorem lie_forward {E : Set (AdditiveWord K × AdditiveWord K)} (h : ¬ LieLaw E) :
    External (lieRed K) (lies K E) allLies := by
  unfold LieLaw at h
  push Not at h
  obtain ⟨G,inst,alg,hG,a,b,t,hne⟩ := h
  by_cases he : LieEngel.Engel G
  · have : CharP K 3 := LieEngel.char_three K he a b t hne
    obtain ⟨p,hq,hp⟩ := lie_cube_tests.{u}
    refine ⟨13,p,hq,?_,?_⟩
    · intro k f
      let M := Cube.Body K f
      have hM : LieModels E M := LieEngel.transfer he a b t hne hG (Cube.engel f)
      refine ⟨M,lieStr M,⟨_,⟨inferInstance,inferInstance,hM,rfl⟩,(lie_reduct K M).symm⟩,
        Cube.tuple f K,?_⟩
      rw [(hp M).1,(hp M).2]
      exact Cube.realize f K
    · intro M s hM
      obtain ⟨g,rfl⟩ := hM
      rw [(hp M).1,(hp M).2]
      exact Cube.exclusion M
  · unfold LieEngel.Engel at he
    push Not at he
    obtain ⟨q,w,hw⟩ := he
    obtain ⟨p,hq,hp⟩ := deriv_tests.{u}
    refine ⟨5,p,hq,?_,?_⟩
    · intro k f
      let M := Run f → G
      let := Derivation.liePower (Run f) G
      let := Derivation.liePowerField K (Run f) G
      have hM : LieModels E M := AdditiveModels.of_coordinates hG id Function.injective_id
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      refine ⟨M,lieStr M,⟨_,⟨inferInstance,inferInstance,hM,rfl⟩,(lie_reduct K M).symm⟩,
        Derivation.tuple f q w,?_⟩
      rw [(hp M).1,(hp M).2]
      exact Derivation.realize f q w hw
    · intro M s hM
      obtain ⟨g,rfl⟩ := hM
      rw [(hp M).1,(hp M).2]
      exact Derivation.exclusion M

/-- In each associative setting the same nine entries work. All products
are read in the semigroup reduct, with no symbol for zero. -/
private theorem assoc_forward {L : Language.{u,u}} (ρ : semiLang.{u} →ᴸ L) (C : Class L)
    {A : Type u} [SemigroupWithZero A] (a z b : A) (hne : a * z * b ≠ 0)
    (pres : ∀ X : Type u, reducts ρ C (X → A) (semiStr (X → A))) :
    External ρ C allSemis := by
  obtain ⟨p,hq,hp⟩ := assoc_tests.{u}
  refine ⟨9,p,hq,?_,?_⟩
  · intro k f
    obtain ⟨t,ht⟩ := assoc_realize f a z b hne
    refine ⟨Run f → A,semiStr _,pres (Run f),t,?_⟩
    rw [(hp _).1,(hp _).2]
    exact ht
  · intro M s hM
    obtain ⟨g,rfl⟩ := hM
    rw [(hp M).1,(hp M).2]
    exact assoc_exclusion M

theorem mul_reduct {R M : Type u} [NonUnitalRing M] (s : R → M → M) :
    @LHom.reduct _ _ (mulRed R) M (addStr (· * ·) s) = semiStr M := by
  apply Structure.ext
  · funext n g
    change SemiFn n at g
    cases g
    rfl
  · funext n r
    exact PEmpty.elim r

theorem ring_forward {E : Set (RingWord × RingWord)} (h : ¬ RingLaw.{u} E) :
    External (mulRed PEmpty.{u+1}) (rings E) allSemis := by
  unfold RingLaw at h
  push Not at h
  obtain ⟨A,inst,hA,a,z,b,hne⟩ := h
  apply assoc_forward _ _ a z b hne
  intro X
  have hM : RingModels E (X → A) :=
    AdditiveModels.of_coordinates hA id Function.injective_id
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ k => nomatch k)
  exact ⟨_,⟨inferInstance,hM,rfl⟩,(mul_reduct PEmpty.elim).symm⟩

theorem algebra_forward {E : Set (AdditiveWord K × AdditiveWord K)} (h : ¬ AlgebraLaw E) :
    External (mulRed K) (algebras K E) allSemis := by
  unfold AlgebraLaw at h
  push Not at h
  obtain ⟨A,inst,modl,tower,com,hA,a,z,b,hne⟩ := h
  apply assoc_forward _ _ a z b hne
  intro X
  have hM : AlgebraModels K E (X → A) :=
    AdditiveModels.of_coordinates hA id Function.injective_id
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact ⟨_,⟨inferInstance,inferInstance,inferInstance,inferInstance,hM,rfl⟩,(mul_reduct (· • ·)).symm⟩

theorem zero_reduct (M : Type u) [SemigroupWithZero M] :
    @LHom.reduct _ _ zeroRed M (zeroStr M) = semiStr M := by
  apply Structure.ext
  · funext n g
    change SemiFn n at g
    cases g
    rfl
  · funext n r
    exact PEmpty.elim r

theorem semi_forward {E : Set (Word × Word)} (h : ¬ TripleLaw.{u} E) :
    External zeroRed.{u} (semis E) allSemis := by
  unfold TripleLaw at h
  push Not at h
  obtain ⟨A,inst,hA,a,z,b,hne⟩ := h
  apply assoc_forward _ _ a z b hne
  intro X
  have hM : Models E (X → A) :=
    hA.sub_power (Function.Embedding.refl _) rfl (fun _ _ => rfl)
  exact ⟨zeroStr _,⟨inferInstance,hM,rfl⟩,(zero_reduct _).symm⟩

#print axioms lie_reduct
#print axioms mul_reduct
#print axioms zero_reduct
#print axioms group_forward
#print axioms lie_forward
#print axioms ring_forward
#print axioms algebra_forward
#print axioms semi_forward

end IU.Root.Ch17.JointGroups.Boundary.Olive

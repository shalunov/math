module
public import IU157Classes
public import IU157Atoms
public import IU157GroupQuotient
public import IU157AddQuotient
public import IU157SemiQuotient

/-! Each threshold law supplies the two-coordinate construction in the
original variety, for its entire language. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

theorem group_mix {E : Set (GroupWord × GroupWord)} (h : GroupLaw.{u} E) :
    CanMix (groups.{u} E) := by
  rintro M s ⟨g,hM,rfl⟩
  obtain ⟨B,gB,R,q,hB,hp,hi,hm,h1,qi,qm⟩ := group_patch hM (h M hM)
  let := groupStr M
  let := groupStr (B × B)
  refine ⟨B,groupStr _,⟨inferInstance,group_models_prod hB hB,rfl⟩,⟨R,q,hp,?_,?_⟩⟩
  · intro n f x y z w hr
    change GroupFn n at f
    cases f with
    | one => exact hp.diag 1 1
    | inv => exact hi _ _ _ _ (hr 0)
    | mul => exact hm _ _ _ _ _ _ _ _ (hr 0) (hr 1)
  · intro n f x y z a b c
    change GroupFn n at f
    cases f with
    | one => exact Prod.ext h1.symm h1.symm
    | inv => exact Prod.ext (qi _ _ _).symm (qi _ _ _).symm
    | mul => exact Prod.ext (qm _ _ _ _ _ _).symm (qm _ _ _ _ _ _).symm

theorem semi_mix {E : Set (Word × Word)} (h : TripleLaw.{u} E) :
    CanMix (semis.{u} E) := by
  rintro M s ⟨g,hM,rfl⟩
  obtain ⟨B,gB,R,q,hB,hp,hm,h0,qm⟩ := semi_patch hM (h M hM)
  let := zeroStr M
  let := zeroStr (B × B)
  refine ⟨B,zeroStr _,⟨inferInstance,hB,rfl⟩,⟨R,q,hp,?_,?_⟩⟩
  · intro n f x y z w hr
    change ZeroFn n at f
    cases f with
    | zero => exact hp.diag 0 0
    | mul => exact hm _ _ _ _ _ _ _ _ (hr 0) (hr 1)
  · intro n f x y z a b c
    change ZeroFn n at f
    cases f with
    | zero => exact Prod.ext h0.symm h0.symm
    | mul => exact Prod.ext (qm _ _ _ _ _ _).symm (qm _ _ _ _ _ _).symm

def AddPatch.mixer {M B K : Type u} [AddCommGroup M] [AddCommGroup B]
    {f : M → M → M} {s : K → M → M} {g : B → B → B} {r : K → B → B}
    (p : AddPatch f s g r) :
    @Mixer (addLang K) M B (addStr f s) (addStr (fun a b => (g a.1 b.1,g a.2 b.2))
      (fun k a => (r k a.1,r k a.2))) := by
  letI := addStr f s
  letI := addStr (fun a b : B × B => (g a.1 b.1,g a.2 b.2)) (fun k a => (r k a.1,r k a.2))
  refine ⟨p.R,p.q,p.patch,?_,?_⟩
  · intro n t x y z w hr
    change AddFn K n at t
    cases t with
    | zero => exact p.patch.diag 0 0
    | neg => exact p.neg _ _ _ _ (hr 0)
    | add => exact p.add _ _ _ _ _ _ _ _ (hr 0) (hr 1)
    | mul => exact p.mul _ _ _ _ _ _ _ _ (hr 0) (hr 1)
    | smul k => exact p.smul k _ _ _ _ (hr 0)
  · intro n t x y z a b c
    change AddFn K n at t
    cases t with
    | zero => exact Prod.ext p.map_zero.symm p.map_zero.symm
    | neg => exact Prod.ext (p.map_neg _ _ _).symm (p.map_neg _ _ _).symm
    | add => exact Prod.ext (p.map_add _ _ _ _ _ _).symm (p.map_add _ _ _ _ _ _).symm
    | mul => exact Prod.ext (p.map_mul _ _ _ _ _ _).symm (p.map_mul _ _ _ _ _ _).symm
    | smul k => exact Prod.ext (p.map_smul k _ _ _).symm (p.map_smul k _ _ _).symm

theorem ring_mix {E : Set (RingWord × RingWord)} (h : RingLaw.{u} E) :
    CanMix (rings.{u} E) := by
  rintro M s ⟨g,hM,rfl⟩
  obtain ⟨B,gB,_,hB,⟨p⟩⟩ := ring_patch hM (h M hM)
  refine ⟨B,addStr (· * ·) PEmpty.elim,⟨inferInstance,hB,rfl⟩,?_⟩
  have m := p.noScalars.mixer
  convert Nonempty.intro m using 3
  funext k
  exact k.elim

variable {K : Type u} [Field K] {E : Set (AdditiveWord K × AdditiveWord K)}

theorem lie_mix (h : LieLaw E) : CanMix (lies K E) := by
  rintro M s ⟨g,l,hM,rfl⟩
  obtain ⟨B,gB,lB,_,hB,⟨p⟩⟩ := lie_patch hM (h M hM)
  exact ⟨B,_,⟨inferInstance,inferInstance,hB,rfl⟩,⟨p.mixer⟩⟩

theorem algebra_mix (h : AlgebraLaw E) : CanMix (algebras K E) := by
  rintro M s ⟨g,l,t,c,hM,rfl⟩
  obtain ⟨B,gB,lB,tB,cB,_,hB,⟨p⟩⟩ := algebra_patch hM (h M hM)
  exact ⟨B,_,⟨inferInstance,inferInstance,inferInstance,inferInstance,hB,rfl⟩,⟨p.mixer⟩⟩

#print axioms group_mix
#print axioms semi_mix
#print axioms ring_mix
#print axioms lie_mix
#print axioms algebra_mix
end IU.Root.Ch17.JointGroups.Boundary.Olive

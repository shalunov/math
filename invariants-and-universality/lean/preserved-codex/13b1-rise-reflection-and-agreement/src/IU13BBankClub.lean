import IU13BCodeColumns
import IU13BRemaining

namespace IU13B1.Bank
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
variable {M E : ZFCModel.{0}} (e : Inclusion M E) {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000


theorem club (two : e.j M.omegaTwo = E.omegaTwo) (p : Club M B) : Club E (e.j B) := by
  refine ⟨two ▸ IU13B1.Large.sub_image e p.sub,?_,?_⟩
  · intro x l
    rw [←two] at l
    obtain ⟨i,m,rfl⟩ := (e.members _ _).mp l
    obtain ⟨j,u,k⟩ := p.unb _ m
    exact ⟨_,(e.mem _ _).mpr u,(e.mem _ _).mpr k⟩
  rintro a l ⟨⟨z,u⟩,k⟩
  rw [←two] at l
  obtain ⟨i,m,rfl⟩ := (e.members _ _).mp l
  obtain ⟨b,n,_⟩ := (e.members _ _).mp u
  apply (e.mem _ _).mpr
  refine p.closed i m ⟨⟨_,n⟩,?_⟩
  intro j v
  obtain ⟨t,w,s,r⟩ := k _ ((e.mem _ _).mpr v)
  obtain ⟨y,f,rfl⟩ := (e.members _ _).mp w
  exact ⟨y,f,(e.mem _ _).mp s,(e.mem _ _).mp r⟩

theorem below (one : e.j M.omegaOne = E.omegaOne) (l : M.mem a M.omegaTwo)
    (cf : E.Cofinality E.omegaOne (e.j a)) : M.Cofinality M.omegaOne a := by
  obtain ⟨f,m,_⟩ := cf.2.1
  have d := (m.2 _ E.laws.omegaOne_spec.2.1).1
  obtain ⟨b,k,_⟩ := (e.members _ _).mp d
  obtain ⟨u,z,w⟩ := onto_of_small (ordinal_small l) ⟨_,k⟩
  refine ⟨M.laws.omegaOne_spec.1,⟨u,z,fun x hx => ?_⟩,?_⟩
  · obtain ⟨i,h,e⟩ := w _ hx
    exact ⟨_,h,.inl e.symm⟩
  rintro y hy ⟨v,n,t⟩
  apply cf.2.2 _ (one ▸ (e.mem _ _).mpr hy)
  refine ⟨_,map_image e n,?_⟩
  intro x hx
  obtain ⟨b,j,rfl⟩ := (e.members _ _).mp hx
  obtain ⟨i,r,s⟩ := t _ j
  refine ⟨_,(e.mem _ _).mpr r,?_⟩
  rw [app_image e n r]
  exact s.imp (congrArg e.j) (e.mem _ _).mpr

end IU13B1.Bank

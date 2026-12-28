import IU11121RowsCovering
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem old_le (R : RandomOver V W k) (sm : V.AtMost a d) :
    W.AtMost (R.old a) (R.old d) := by
  obtain ⟨f,m,i⟩ := sm
  obtain ⟨mf,ev⟩ := lift_map R m
  refine ⟨_,mf,?_⟩
  intro u v hu hv e
  obtain ⟨x,hx,rfl⟩ := (R.membership _ _).mp hu
  obtain ⟨y,hy,rfl⟩ := (R.membership _ _).mp hv
  rw [ev _ hx,ev _ hy] at e
  exact congrArg _ (i _ _ hx hy (R.inj _ _ e))

theorem old_successor (R : RandomOver V W k) (cw : V.InfiniteCard w)
    (nv : V.Next w v) (ord : W.Ordinal (R.old v))
    (big : ¬ W.AtMost (R.old v) (R.old w)) :
    W.Next (R.old w) (R.old v) := by
  have le (a) (ma : W.mem a (R.old v)) : W.AtMost a (R.old w) := by
    obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp ma
    exact old_le R (below_next nv cw mx)
  refine ⟨⟨ord,fun a ma eq => big (ZFCModel.trans (sym_bound eq) (le _ ma))⟩,
    (lift_mem R _ _).mpr nv.2.1,?_⟩
  intro a ca h
  rcases ord_compare ord ca.1 with s|m
  · left
    rcases ord_compare ca.1 ord with t|n
    · exact W.laws.ext _ _ fun i => ⟨t i,s i⟩
    exact (smaller ca h (le _ n)).elim
  exact .inr m

theorem same_next (na : V.Next w a) (nd : V.Next w d) : a = d := by
  rcases na.2.2 _ nd.1 nd.2.1 with e|h
  · exact e
  rcases nd.2.2 _ na.1 na.2.1 with e|m
  · exact e.symm
  exact (not_self V _ (na.1.1.1 _ m _ h)).elim

variable [Countable V.obj] (old : Construction V k j x b c f g)
    (A : Presentation (randomOrder V.laws old.complete.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G)
local notation "𝓔" => extension A gen
local notation "ℛ" => randomOver old.complete A gen

theorem random_successor (cw : V.InfiniteCard w) (nv : V.Next w v) :
    (𝓔).Next ((ℛ).old w) ((ℛ).old v) := by
  apply old_successor ℛ cw nv (old_ordinal A gen nv.1.1)
  intro h
  exact smaller nv.1 nv.2.1 (cardinal_cover old.asData A gen cw h)

theorem random_aleph :
    (ℛ).old V.omegaOne = (𝓔).omegaOne ∧ (ℛ).old V.omegaTwo = (𝓔).omegaTwo := by
  have h := random_successor old A gen ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  rw [lift_omega] at h
  have e := same_next h (𝓔).laws.omegaOne_spec
  have h' := random_successor old A gen ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
    V.laws.omegaTwo_spec
  rw [e] at h'
  exact ⟨e,same_next h' (𝓔).laws.omegaTwo_spec⟩

end
end IU11121.Spectra.FreshRows

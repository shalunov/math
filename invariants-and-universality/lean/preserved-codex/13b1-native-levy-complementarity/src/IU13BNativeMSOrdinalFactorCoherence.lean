import IU13BNativeMSStageOrdinalFactors

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

theorem native_ordinal_factor_exact_value {B C U V α F G T S L K p J : M.obj}
    (a : OrdPowerPresentation M B U α F T L)
    (b : OrdPowerPresentation M C V α G S K)
    (j : NativeOrdinalFactorRecord M C T S L K p J)
    {f g : M.obj} (ff : M.mem f F) (gg : M.mem g G) (q : PullFunction M C p f g) :
    M.app J (M.app L f) = M.app K g :=
  map_at j.1 (j.2.1 _ _ _ _ (a.rank.2 _ ff).2 (b.rank.2 _ gg).2 q)

/-- Original factor maps commute literally along the nested old label
restrictions. The intermediate pullback is a real internally coded
function; no external representative choice or ordinal comparison is
needed. -/
theorem native_ordinal_factors_compose {B C D U V W α
    F G K T S R L H Q p q r J J' J'' : M.obj}
    (a : OrdPowerPresentation M B U α F T L)
    (b : OrdPowerPresentation M C V α G S H)
    (c : OrdPowerPresentation M D W α K R Q)
    (pM : M.Map p C B) (qM : M.Map q D C) (rM : M.Map r D B)
    (pr : ∀ x, M.mem x D → M.app r x = M.app p (M.app q x))
    (j : NativeOrdinalFactorRecord M C T S L H p J)
    (j' : NativeOrdinalFactorRecord M D S R H Q q J')
    (j'' : NativeOrdinalFactorRecord M D T R L Q r J'') :
    ∀ x, M.mem x T → M.app J'' x = M.app J' (M.app J x) := by
  intro x xt
  obtain ⟨f,ff,rfl⟩ := a.onto _ xt
  have fM := (a.maps _).mp ff
  obtain ⟨g,gM,gp⟩ := internal_map_compose pM fM
  obtain ⟨h,hM,hq⟩ := internal_map_compose qM gM
  have gg := (b.maps _).mpr gM
  have hh := (c.maps _).mpr hM
  have gp' := (def_pull_function_iff pM fM gM).mpr gp
  have hq' := (def_pull_function_iff qM gM hM).mpr hq
  have hp : PullFunction M D r f h := (def_pull_function_iff rM fM hM).mpr (by
    intro y yd
    exact (hq _ yd).trans ((gp _ (qM.2 _ yd).1).trans (congrArg (M.app f) (pr _ yd).symm)))
  rw [native_ordinal_factor_exact_value a c j'' ff hh hp,
    native_ordinal_factor_exact_value a b j ff gg gp',
    native_ordinal_factor_exact_value b c j' gg hh hq']

end IU13B1.Large

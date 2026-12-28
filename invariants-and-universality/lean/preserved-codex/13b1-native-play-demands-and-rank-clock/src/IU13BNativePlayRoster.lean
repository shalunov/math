import IU13BRunLists
import IU13BRankOccurs
import IUBankCardinals

set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RealRun.Native
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel.Columns13B1 IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.RealRun IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
open IU13B1.Reflection
open IU13B2.Dyadic IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU16410.CohenRealization

variable {M : ZFCModel.{0}} {B κ δ : M.obj}

/-- The actual checked stage/column bank gives an internal injection of
the model's reals into its second uncountable cardinal. Repetitions in
the bank are allowed; selecting one slot per real gives disjoint codes. -/
theorem actual_real_bank_small (bank : output M M.omegaTwo M.omegaOne M.omega B)
    (covered : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u) :
    M.AtMost (M.power M.omega) M.omegaTwo := by
  obtain ⟨J,jp⟩ := M.cartesian M.omegaTwo M.omegaOne
  obtain ⟨S,sp⟩ := M.cartesian M.omegaTwo M.omegaTwo
  obtain ⟨_,rel⟩ := M.relate (M.power M.omega) J (M.env B)
    (fun u => ∃ a c, u 1 = M.ordered a c ∧ entry M (u 2) a c (u 0))
    (by unfold entry; sets16410)
  change M.Rel (M.power M.omega) J _ (fun u j =>
    ∃ a c, j = M.ordered a c ∧ entry M B a c u) at rel
  have code : M.AtMost (M.power M.omega) J := by
    apply disjoint_codes rel
    · intro u hu
      obtain ⟨a,_,b,c,_,p⟩ := covered _ hu
      obtain ⟨bh,ch,_⟩ := (entry_iff bank).mp p
      exact ⟨_,(jp _).mpr ⟨b,c,bh,ch,rfl⟩,b,c,rfl,p⟩
    · rintro u v j _ _ _ ⟨a,b,eq,h⟩ ⟨c,d,eq',h'⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.symm.trans eq')
      exact ((entry_iff bank).mp h).2.2.symm.trans ((entry_iff bank).mp h').2.2
  have ob := M.laws.omegaTwo_spec
  exact trans code (trans (product_bound jp sp (M.refl_bound _) (sub_bound (ob.1.1.1 _ ob.2.1)))
    (square (two_inf M) sp))

private theorem actual_decode {A I f a₀ : M.obj} (fm : M.Map f A I) (inj : M.InjOn f A)
    (ha₀ : M.mem a₀ A) :
    ∃ g, M.Map g I A ∧ M.Onto g I A ∧ ∀ a, M.mem a A → M.app g (M.app f a) = a := by
  obtain ⟨_,r⟩ := M.relate I A (push f (M.env a₀))
    (fun v => M.atPair (v 2) (v 1) (v 0) ∨
      ((∀ a, ¬M.atPair (v 2) a (v 0)) ∧ v 1 = v 3))
    (by sets16410)
  change M.Rel I A _ (fun i a => M.atPair f a i ∨
    ((∀ t, ¬M.atPair f t i) ∧ a = a₀)) at r
  obtain ⟨g,gm,dec⟩ := select r (fun i _ => by
    by_cases h : ∃ a, M.atPair f a i
    · obtain ⟨a,p⟩ := h
      exact ⟨a,(pair_domain fm p).1,.inl p⟩
    · exact ⟨a₀,ha₀,.inr ⟨fun a p => h ⟨a,p⟩,rfl⟩⟩)
  have exact_inv (a : M.obj) (ha : M.mem a A) : M.app g (M.app f a) = a := by
    have f' := fm.2 _ ha
    exact inj _ _ (gm.2 _ f'.1).1 ha
      (map_at fm ((dec _ f'.1).resolve_right (fun h => h.1 _ f'.2)))
  exact ⟨g,gm,fun a ha => ⟨_,(fm.2 a ha).1,exact_inv a ha⟩,exact_inv⟩

/-- Pair-of-pairs is the actual four-real play code used by the original
payoff. There is an internally coded inclusion into \(\omega_2\) and a
total roster on that same ordinal, not a larger unbounded class of
external choices. No local signed response is assumed or produced. -/
theorem actual_four_play_roster (bank : output M M.omegaTwo M.omegaOne M.omega B)
    (covered : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u)
    (k : M.Ordinal κ) (lo : M.mem M.omegaTwo δ) (hi : M.mem δ κ) :
    ∃ P Q code roster,
      M.Product (M.power M.omega) (M.power M.omega) P ∧ M.Product P P Q ∧
      M.mem M.omegaTwo κ ∧
      M.Map code Q M.omegaTwo ∧ M.InjOn code Q ∧
      M.Map roster M.omegaTwo Q ∧ M.Onto roster M.omegaTwo Q ∧
      ∀ q, M.mem q Q → M.app roster (M.app code q) = q := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,q⟩ := M.cartesian P P
  obtain ⟨S,s⟩ := M.cartesian M.omegaTwo M.omegaTwo
  have r := actual_real_bank_small bank covered
  have pp : M.AtMost P M.omegaTwo := trans (product_bound p s r r) (square (two_inf M) s)
  obtain ⟨code,cm,ci⟩ := trans (product_bound q s pp pp) (square (two_inf M) s)
  have er : M.mem M.empty (M.power M.omega) := (M.laws.power_spec _ _).mpr
    (fun y hy => (M.laws.empty_spec y hy).elim)
  let p₀ := M.ordered M.empty M.empty
  have ep : M.mem p₀ P := (p _).mpr ⟨_,_,er,er,rfl⟩
  have eq : M.mem (M.ordered p₀ p₀) Q := (q _).mpr ⟨_,_,ep,ep,rfl⟩
  obtain ⟨roster,rm,rr,read⟩ := actual_decode cm ci eq
  exact ⟨P,Q,code,roster,p,q,k.1 _ hi _ lo,cm,ci,rm,rr,read⟩

variable {V : ZFCModel.{0}} {F L T D : V.obj}
variable {φ ψ : Formula} {G : Set V.obj}

/-- The roster is collected in the very same generic extension as the
original stage-list producer. The only ordinal bounds consumed are the
actual preserved bounds supplied by the original final frame. -/
theorem stage_four_play_roster (sys : System V F L T D φ ψ) (hc : CH V)
    (P : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {k d : (extension P g).obj}
    (ko : (extension P g).Ordinal k)
    (lo : (extension P g).mem (extension P g).omegaTwo d) (hi : (extension P g).mem d k) :
    let E := extension P g
    ∃ K Q code roster,
      E.Product (E.power E.omega) (E.power E.omega) K ∧ E.Product K K Q ∧
      E.mem E.omegaTwo k ∧ E.Map code Q E.omegaTwo ∧ E.InjOn code Q ∧
      E.Map roster E.omegaTwo Q ∧ E.Onto roster E.omegaTwo Q ∧
      ∀ q, E.mem q Q → E.app roster (E.app code q) = q := by
  obtain ⟨_,_,_,_,B,_,_,_,bank,cover⟩ := stage_list sys hc P g
  exact actual_four_play_roster (B := B) bank cover ko lo hi

end IU13B1.RealRun.Native

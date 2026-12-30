import IU13BNativeRule5Unbounded
import IU13BNativeRule5Critical
import IU13BNativeRule5Names

/- The staged native_actual_cofinal_woodin_bank proof is verbatim
below. Bind its two helpers to the independent checked versions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock.Rule5
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

private theorem native_strongbelow_inaccessible_critical
    {δ W Q κ : V.obj} (ha : Inaccessible V δ) (w : levels V δ W)
    (kd : V.mem κ δ) (c : V.Card κ) (ωκ : V.mem V.omega κ)
    (s : StrongBelow V δ Q κ) : Inaccessible V κ :=
  native_rule5_strongbelow_critical ha w kd c ωκ s

/-- The exact selected signed bank has genuine inaccessible critical
points above every internal bound below the same Woodin. Work with
the actual hierarchy used for the bank; the hierarchy in the Woodin
witness may be a different code, whose δ-row agrees. -/
theorem native_actual_cofinal_woodin_bank
    {δ W Q ζ : V.obj} (wood : Woodin V δ) (w : levels V δ W)
    (bank : V.sub Q (V.app W δ)) (zd : V.mem ζ δ) :
    ∃ κ, V.mem ζ κ ∧ V.mem κ δ ∧ Inaccessible V κ ∧
      StrongBelow V δ Q κ := by
  have ina := wood.1
  have od := ina.1.1
  have lim := inaccessible_no_last_rank ina
  have wd := ina.2.1
  have choose : ∃ a, V.mem a δ ∧ V.mem ζ a ∧ V.mem V.omega a := by
    rcases od.2.2 _ _ zd wd with h | h | h
    · exact ⟨V.succ V.omega, lim _ wd, h.symm ▸ at_top V V.omega, at_top _ _⟩
    · exact ⟨V.succ V.omega, lim _ wd, (V.mem_succ _ _).mpr (.inl h), at_top _ _⟩
    · exact ⟨V.succ ζ, lim _ zd, at_top _ _, (V.mem_succ _ _).mpr (.inl h)⟩
  obtain ⟨a, ad, za, wa⟩ := choose
  obtain ⟨W', w', select⟩ := wood.2
  have agree := w.agree w' od (at_top _ _) (at_top _ _)
  have selectW (D : V.obj) (d : V.sub D (V.app W δ)) :
      ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
        ∀ l, V.mem κ l → V.mem l δ → Strength V δ D κ l :=
    select D (agree ▸ d)
  obtain ⟨κ, ak, kd, card, week, strong⟩ :=
    native_unbounded_bank_strength ina w selectW bank ad wa
  have strength : StrongBelow V δ Q κ := strong
  have zk := (ord_mem od kd).1 _ ak _ za
  exact ⟨κ, zk, kd, native_strongbelow_inaccessible_critical ina w kd card week strength, strength⟩

end IU13B1.RankClock

import IU13BNativeAbsorbRealTrack
import CrossCoding

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge
open IU13B1.Skipped IU13B2.Dyadic.StemCode

variable {M : ZFCModel.{0}} {π : M.obj}

/-- Project once over the fourth variable of the actual Borel matrix and
retain the outer witness variable as one of three visible Cantor rows.
The result exactly packages the original two-real payoff. -/
theorem two_closed_body {P : M.obj → M.obj → Prop} (grid : Grid M π)
    (h : Two M P) :
    ∃ Y S, Baire M Y ∧ Rank.Height.closed M Y S ∧
      ∀ l r, real M l → real M r →
        (P l r ↔ ∃ z a, real M z ∧ real M a ∧ Inputs M π l r z a ∧
          ¬∃ c, M.mem c Y ∧ M.atPair S a c) := by
  classical
  obtain ⟨F,ev,law⟩ := h
  obtain ⟨G,reg,unpack⟩ := unpack_registers M π
  let third := M.succ M.two
  obtain ⟨A,bb,bread⟩ := ev _ _ _ _ (reg M.empty) (reg M.one) (reg M.two) (reg third)
  obtain ⟨Y,T,byr,cl,_,neg⟩ := internal_borel_closed_both bb false
  obtain ⟨S,scl,absorbed⟩ := absorb_real_track_closed grid third byr cl
  have nw₀ := M.laws.infinity.1.1
  have nw₁ := M.laws.infinity.1.2 _ nw₀
  have nw₂ := M.laws.infinity.1.2 _ nw₁
  have nw₃ : M.mem third M.omega := M.laws.infinity.1.2 _ nw₂
  have memNe {u v : M.obj} : M.mem u v → u ≠ v := by
    intro m e
    subst v
    exact IU16410.not_self M _ m
  have e₀ : M.empty ≠ third := (M.succ_ne _).symm
  have e₁ : M.one ≠ third :=
    memNe ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))))
  have e₂ : M.two ≠ third := memNe ((M.mem_succ _ _).mpr (.inr rfl))
  have rawRead (l r z a w raw : M.obj) (lR : real M l) (rR : real M r) (zR : real M z)
      (wR : real M w) (rawR : real M raw) (inp : Inputs M π l r z a)
      (put : PutRow M M.omega π third a w raw) :
      M.mem raw A ↔ F l r z w := by
    have a₀ : IU13B1.Skipped.Row M π a M.empty l := fun n nw => (inp _ nw).1
    have a₁ : IU13B1.Skipped.Row M π a M.one r := fun n nw => (inp _ nw).2.1
    have a₂ : IU13B1.Skipped.Row M π a M.two z := fun n nw => (inp _ nw).2.2
    have h₀ := unpack _ _ _ lR rawR (put_row_retains grid put e₀ a₀)
    have h₁ := unpack _ _ _ rR rawR (put_row_retains grid put e₁ a₁)
    have h₂ := unpack _ _ _ zR rawR (put_row_retains grid put e₂ a₂)
    have h₃ := unpack _ _ _ wR rawR (put_row_written grid nw₃ put)
    simpa only [h₀,h₁,h₂,h₃] using bread raw rawR
  have witness_iff (l r z a : M.obj) (lR : real M l) (rR : real M r)
      (zR : real M z) (aR : real M a) (inp : Inputs M π l r z a) :
      (∃ c, M.mem c Y ∧ M.atPair S a c) ↔ ∃ w, real M w ∧ ¬F l r z w := by
    refine (absorbed _ aR).trans ⟨?_ ,?_⟩
    · rintro ⟨w,b,raw,wR,bY,put,hit⟩
      have rawR : real M raw := (M.laws.power_spec _ _).mpr (fun _ h => ((put _).mp h).1)
      exact ⟨w,wR,((not_congr (rawRead _ _ _ _ _ _ lR rR zR wR rawR inp put))).mp
        ((neg _ rawR).mp ⟨b,bY,hit⟩)⟩
    · rintro ⟨w,wR,no⟩
      obtain ⟨raw,rawR,put⟩ := put_row_exists M π third a w
      obtain ⟨b,bY,hit⟩ := (neg _ rawR).mpr
        ((not_congr (rawRead _ _ _ _ _ _ lR rR zR wR rawR inp put)).mpr no)
      exact ⟨w,b,raw,wR,bY,put,hit⟩
  refine ⟨Y,S,byr,scl,?_⟩
  intro l r lR rR
  refine (law _ _ lR rR).trans ⟨?_ ,?_⟩
  · rintro ⟨z,zR,all⟩
    obtain ⟨a,aR,inp,_⟩ := four_rows grid l r z M.empty
    exact ⟨z,a,zR,aR,inp,fun bad =>
      let ⟨w,wR,n⟩ := (witness_iff _ _ _ _ lR rR zR aR inp).mp bad
      n (all _ wR)⟩
  · rintro ⟨z,a,zR,aR,inp,no⟩
    exact ⟨z,zR,fun w wR => Classical.byContradiction (fun n =>
      no ((witness_iff _ _ _ _ lR rR zR aR inp).mpr ⟨w,wR,n⟩))⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

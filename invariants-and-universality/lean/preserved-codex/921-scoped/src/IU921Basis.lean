import IU921RankTests
open Primrec Set
namespace InvariantsUniversality.TypicalConstantSelection

def Digit (X : RankIndex → Prop) (p : ℕ × ℕ) : Prop :=
  ∃ t : Word, t.length = p.1+1 ∧ Chosen (Allowed X) t ∧ t.getD p.1 0 = p.2

theorem both_digit : Both fun f p => Digit (bit f) p := by
  unfold Digit
  apply both_ex
  apply Both.inter (both_cp (Primrec.eq.comp (list_length.comp snd)
    (nat_add.comp (fst.comp fst) (const 1))).computablePred)
  apply Both.inter (both_chosen snd)
  exact both_cp (Primrec.eq.comp ((list_getD 0).comp snd (fst.comp fst))
    (snd.comp fst)).computablePred

theorem digit_spec {X : RankIndex → Prop} {y : Baire}
    (hy : ∀ n, Least (Allowed X) (pref y n) (y n)) (p : ℕ × ℕ) :
    Digit X p ↔ y p.1 = p.2 := by
  constructor
  · rintro ⟨t,hl,hc,hd⟩
    have e := (chosen_iff hy t).mp hc
    rw [hl] at e
    rw [e,pref_getD _ _ (Nat.lt_succ_self _)] at hd
    exact hd
  · intro he
    exact ⟨pref y (p.1+1),plen _ _,(chosen_iff hy _).mpr (by simp),
      (pref_getD _ _ (Nat.lt_succ_self _)).trans he⟩

theorem bit_encoding (X : RankIndex → Prop) : ∃ f, bit f = X := by
  classical
  refine ⟨fun n => if X (decodeD n) then 0 else 1,?_⟩
  funext i
  apply propext
  simp [bit]

theorem hyp_of_rules {T N : Tree} {u v : Word} {X : RankIndex → Prop}
    (ht : ComputablePred T) (hn : ComputablePred N) (h : WellFounded (Next T N u v))
    (hx : Rules T N u v X) {y : Baire} (hy : ∀ n, Least (Allowed X) (pref y n) (y n)) :
    Hyperarithmetic y := by
  have hc := both_rules (α := ℕ × ℕ) (u := u) (v := v) ht hn
  obtain ⟨g,hg⟩ := bit_encoding X
  constructor
  · have e : {p : ℕ × ℕ | y p.1 = p.2} =
        {p | ∃ f, Rules T N u v (bit f) ∧ Digit (bit f) p} := by
      ext p
      constructor
      · intro e
        exact ⟨g,hg.symm ▸ hx,hg.symm ▸ (digit_spec hy p).mpr e⟩
      · rintro ⟨f,hf,hd⟩
        rw [rules_unique h hf hx] at hd
        exact (digit_spec hy p).mp hd
    rw [e]
    exact (hc.1.inter both_digit.1).exists_real
  · have e : {p : ℕ × ℕ | y p.1 ≠ p.2} =
        {p | ∃ f, Rules T N u v (bit f) ∧ ¬Digit (bit f) p} := by
      ext p
      constructor
      · intro e
        exact ⟨g,hg.symm ▸ hx,hg.symm ▸ mt (digit_spec hy p).mp e⟩
      · rintro ⟨f,hf,hd⟩
        rw [rules_unique h hf hx] at hd
        exact mt (digit_spec hy p).mpr hd
    rw [e]
    exact (hc.1.inter both_digit.2).exists_real

/-- A nonempty lightface Δ¹₁ Kσ subset of Baire space has a point whose
digit graph and its complement are projections of recursive trees. -/
theorem effective_basis {S : Set Baire} (he : LightfaceSet S) (hk : IsSigmaCompact S)
    (hne : S.Nonempty) : ∃ y ∈ S, Hyperarithmetic y := by
  obtain ⟨T,u,v,K,ht,hK,hs,⟨x,w,hb,hu,hv⟩,ha⟩ := compact_patch he.1 hk hne
  obtain ⟨N,hn,hn'⟩ := he.2
  have wf := next_wf (realized_safe hn' hK hs ha)
  obtain ⟨X,hx⟩ := rules_exist wf
  have safe := safe_allowed wf hx
  have v0 : Viable (Allowed X) [] := by
    intro n
    refine ⟨pref x n,List.nil_prefix,(plen _ _).ge,fun i hi => ?_⟩
    rw [plen] at hi
    rw [ptake _ hi]
    exact keep_realized wf hx ⟨x,w,hb,hu,hv,by simp⟩
  obtain ⟨y,hy,hl⟩ := choose_path safe v0
  exact ⟨y,avoid_complement hn' safe hy,hyp_of_rules ht hn wf hx hl⟩

end InvariantsUniversality.TypicalConstantSelection

import IU923Basis

/-! Certify all positive instances of a projected predicate with one
real variable, while keeping tape zero available for an arbitrary real. -/

namespace IU923

open InvariantsUniversality.JPCube.Effective
open Encodable (encode)

theorem oracle_of_proj {α : Type} [Primcodable α] {P : α → Prop}
    (h : proj (fun a : α => fun _ => encode a) P) :
    ∃ R : RealVar → α → Prop, Ar R ∧ (∀ r a, R r a → P a) ∧
      ∀ b : B, ∃ r, tape 0 r = b ∧ ∀ a, P a → R r a := by
  obtain ⟨t, ht⟩ := h
  let R := fun (r : RealVar) (a : α) => ∀ n,
    run t (Nat.pair (pre (fun _ => encode a) n) (pre (tape (encode a + 1) r) n)) = 0
  refine ⟨R, ?_, fun r a hr => (ht a).mpr ⟨tape (encode a + 1) r, hr⟩, ?_⟩
  · have hc : Computable (fun p : α × ℕ => pre (fun _ => encode p.1) p.2) := by
      have hp := Primrec.nat_iff.mpr (PR.tabulate .fst).run_nat_primrec
      refine (hp.comp (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        Primrec.snd)).to_comp.of_eq (fun p => ?_)
      simp [PR.run_tabulate]
    have hw := (Basis.witness_word_fn.sub
      ((Computable.encode.comp Computable.fst).pair (Computable.snd (α := α) (β := ℕ)))).map
      Computable.encode
    have hr := ((Fn.lift hc).map₂ hw Primrec₂.natPair.to_comp).map
      (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp
    exact Ar.all (hr.eq (.lift (Computable.const 0)))
  · intro b
    have hex (a : α) : ∃ w : B, P a → ∀ n,
        run t (Nat.pair (pre (fun _ => encode a) n) (pre w n)) = 0 := by
      by_cases ha : P a
      · obtain ⟨w, hw⟩ := (ht a).mp ha
        exact ⟨w, fun _ => hw⟩
      · exact ⟨b, fun hp => (ha hp).elim⟩
    choose v hv using hex
    let V : ℕ → B := Function.extend encode v (fun _ => b)
    obtain ⟨r, hr⟩ := tape_surj (fun i => Nat.casesOn i b V)
    refine ⟨r, hr 0, fun a ha => ?_⟩
    have hw : tape (encode a + 1) r = v a :=
      (show tape (encode a + 1) r = V (encode a) from hr _).trans
        (Encodable.encode_injective.extend_apply v (fun _ => b) a)
    unfold R
    rw [hw]
    exact hv a ha

end IU923

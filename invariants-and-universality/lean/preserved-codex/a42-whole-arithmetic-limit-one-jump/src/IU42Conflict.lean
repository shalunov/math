/-
An actual jump test for disagreement and a total procedure returning a
witness in the positive case. Repeating a coordinate at arbitrarily long
prefix lengths avoids any need for a convergence modulus.
-/
import IU42Merge

set_option autoImplicit false
noncomputable section
namespace IUA42

def report (k : ℕ) (a b : Option ℕ) : Option ℕ :=
  a.bind fun v => b.bind fun w => if v = w then none else some (Nat.pair k (Nat.pair v w))

theorem report_pr : Primrec fun z : ℕ × Option ℕ × Option ℕ => report z.1 z.2.1 z.2.2 := by
  have h : Primrec (fun t : ((ℕ × Option ℕ × Option ℕ) × ℕ) × ℕ =>
      if t.1.2 = t.2 then (none : Option ℕ) else some (Nat.pair t.1.1.1 (Nat.pair t.1.2 t.2))) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) .snd) (.const none)
      (Primrec.option_some.comp (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)))
  exact (Primrec.fst.comp .snd).option_bind
    ((Primrec.snd.comp (Primrec.snd.comp .fst)).option_bind h.to₂).to₂

def triple (p q j : ℕ) := Nat.pair p (Nat.pair q j)
theorem triple_pr {α : Type} [Primcodable α] {p q j : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hj : Primrec j) : Primrec fun x => triple (p x) (q x) (j x) :=
  Primrec₂.natPair.comp hp (Primrec₂.natPair.comp hq hj)

def clashTest (z : ℕ × List ℕ) : Option ℕ :=
  let p := z.1.unpair.1
  let q := z.1.unpair.2.unpair.1
  let j := z.1.unpair.2.unpair.2
  let k := z.2.length.unpair.1
  report k (sim p (Nat.pair j k) z.2) (sim q (Nat.pair j k) z.2)

theorem clashTest_pr : Primrec clashTest := by
  have hu : Primrec fun z : ℕ × List ℕ => z.1.unpair := Primrec.unpair.comp .fst
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  have hk : Primrec fun z : ℕ × List ℕ => z.2.length.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.list_length.comp .snd))
  have hi := Primrec₂.natPair.comp (Primrec.snd.comp hv) hk
  have h := report_pr.comp (hk.pair ((sim_comp (Primrec.fst.comp hu) hi .snd).pair
    (sim_comp (Primrec.fst.comp hv) hi .snd)))
  exact h

def clash (y : Tape) (p q j : ℕ) : Bool := J y (probe clashTest_pr (triple p q j))

theorem test_eq (y : Tape) (p q j n : ℕ) :
    clashTest (triple p q j,pref y n) = report n.unpair.1
      (sim p (Nat.pair j n.unpair.1) (pref y n))
      (sim q (Nat.pair j n.unpair.1) (pref y n)) := by
  simp only [clashTest,triple,Nat.unpair_pair,pref_len]

def Evidence (y : Tape) (p q j d : ℕ) : Prop :=
  ∃ k v w, d = triple k v w ∧ v ∈ phi y p (Nat.pair j k) ∧
    w ∈ phi y q (Nat.pair j k) ∧ v ≠ w

theorem test_sound {y : Tape} {p q j n d : ℕ}
    (h : clashTest (triple p q j,pref y n) = some d) : Evidence y p q j d := by
  rw [test_eq,report] at h
  obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp hw
  split at he
  · contradiction
  next hne =>
    exact ⟨_,v,w,(Option.some.inj he).symm,(sim_tracks y _ _).sound hv,
      (sim_tracks y _ _).sound hw,hne⟩

theorem clash_iff (y : Tape) (p q j : ℕ) : clash y p q j = true ↔ Conflict y p q j := by
  rw [clash,probe_true]
  constructor
  · rintro ⟨n,d,h⟩
    obtain ⟨k,v,w,_,hv,hw,hne⟩ := test_sound h
    exact ⟨k,v,w,hv,hw,hne⟩
  · rintro ⟨k,v,w,hv,hw,hne⟩
    obtain ⟨b,hb⟩ := ((sim_tracks y _ _).full hv).and ((sim_tracks y _ _).full hw)
    obtain ⟨hv',hw'⟩ := hb (Nat.pair k b) (Nat.right_le_pair k b)
    refine ⟨Nat.pair k b,triple k v w,?_⟩
    rw [test_eq]
    simp only [Nat.unpair_pair,hv',hw',report,Option.bind_some,ite_eq_right hne,triple]

end IUA42

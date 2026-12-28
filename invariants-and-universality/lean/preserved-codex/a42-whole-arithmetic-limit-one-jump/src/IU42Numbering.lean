/-
Checks on the fixed numbering. The representation theorem for
Mathlib's Nat.RecursiveIn is in IU42Acceptable. Here the universal index,
s-m-n map, oracle index and jump separation are uniform in the oracle.
-/
import IU42Jump

set_option autoImplicit false
noncomputable section
namespace IUA42

theorem represents {a : Test} (ha : Primrec a) {f : Tape → ℕ → ℕ →. ℕ}
    (h : ∀ y d i, Tracks (f y d i) fun k => a (d,i,pref y k)) :
    ∃ c, ∀ y d, phi y (Nat.pair c d) = f y d := by
  obtain ⟨c,hc⟩ := compiler ha
  refine ⟨c,fun y d => funext fun i => Part.ext fun v => ⟨?_,?_⟩⟩
  · intro hv
    obtain ⟨k,hk⟩ := hc.sound hv
    exact (h y d i).sound hk
  · intro hv
    exact hc.answer (fun _ _ hu => Part.mem_unique ((h y d i).sound hu) hv)
      ((h y d i).full hv).get

theorem universal_index :
    ∃ u, ∀ y e i, phi y u (Nat.pair e i) = phi y e i := by
  have ha : Primrec fun z : ℕ × ℕ × List ℕ =>
      sim z.2.1.unpair.1 z.2.1.unpair.2 z.2.2 :=
    sim_comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp .snd)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd)
  obtain ⟨c,hc⟩ := represents ha (f := fun y _ i => phi y i.unpair.1 i.unpair.2)
    (fun y _ i => sim_tracks y _ _)
  exact ⟨Nat.pair c 0,fun y e i => by rw [hc]; simp⟩

theorem parameter_theorem :
    ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ ∀ y e d i,
      phi y (s e d) i = phi y e (Nat.pair d i) := by
  have ha : Primrec fun z : ℕ × ℕ × List ℕ =>
      sim z.1.unpair.1 (Nat.pair z.1.unpair.2 z.2.1) z.2.2 :=
    sim_comp (Primrec.fst.comp (Primrec.unpair.comp .fst))
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.unpair.comp .fst))
        (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
  obtain ⟨c,hc⟩ := represents ha (f := fun y d i => phi y d.unpair.1 (Nat.pair d.unpair.2 i))
    (fun y _ _ => sim_tracks y _ _)
  refine ⟨fun e d => Nat.pair c (Nat.pair e d),
    (Primrec₂.natPair.comp (.const c) (Primrec₂.natPair.comp .fst .snd)).to₂,?_⟩
  intro y e d i
  rw [hc]
  simp

theorem oracle_index : ∃ r, ∀ y, phi y r = oracle y := by
  have ha : Primrec fun z : ℕ × ℕ × List ℕ => z.2.2[z.2.1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)
  obtain ⟨c,hc⟩ := represents ha (f := fun y _ => oracle y) fun y _ i => track_get y i
  exact ⟨Nat.pair c 0,fun y => hc y 0⟩

theorem jump_separation (y : Tape) : ¬ Red (J y) y := by
  intro h
  have ht := (Primrec.cond (Primrec.id (α := Bool)) (.const (none : Option ℕ))
    (.const (some 0))).computableIn.comp (readBit h)
  have hh := RecursiveIn.iff_nat.mp ht.ofOption
  obtain ⟨e,he⟩ := (recursive_iff_code _ _).mp hh
  have hdiag := J_true y e
  rw [he] at hdiag
  cases hj : J y e <;> simp [hj] at hdiag

end IUA42

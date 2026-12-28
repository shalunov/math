/-
A single interpreter for changing representatives at every height.
Its code depends on the three fixed reductions, never on the data word
or the height. The two nontrivial reductions are x ≤ u and F(u) ≤ F(x).
-/
import IU42Words

set_option autoImplicit false
noncomputable section
namespace IUA42

def wrapTest (r a e : ℕ) (z : ℕ × ℕ × List ℕ) : Option ℕ :=
  let w := z.1.unpair.1
  let n := z.1.unpair.2
  let j := z.2.1.unpair.1
  let k := z.2.1.unpair.2
  let L := z.2.2
  if j = 0 then sim e k L else
    sim (program w n) (Nat.pair j (reindex r j k)) (sub a 0 L)

theorem wrapTest_pr (r a e : ℕ) : Primrec (wrapTest r a e) := by
  have hw : Primrec (fun z : ℕ × ℕ × List ℕ => z.1.unpair) := Primrec.unpair.comp .fst
  have hi : Primrec (fun z : ℕ × ℕ × List ℕ => z.2.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp .snd)
  have hj := Primrec.fst.comp hi
  have hk := Primrec.snd.comp hi
  have hp := program_pr.comp (Primrec.fst.comp hw) (Primrec.snd.comp hw)
  have hl : Primrec fun z : ℕ × ℕ × List ℕ => z.2.2 := Primrec.snd.comp .snd
  have hq := Primrec₂.natPair.comp hj ((reindex_pr r).comp hj hk)
  exact Primrec.ite (Primrec.eq.comp hj (.const 0)) (sim_comp (.const e) hk hl)
    (sim_comp hp hq (sub_comp (.const a) (.const 0) hl))

theorem wrap_correct {x u y v : Tape} {r a e w n : ℕ}
    (hr : Reads u r x) (ha : Reads y a v) (he : Reads y e x)
    (hw : Correct u v n (program w n)) :
    Correct x y n (program (pack (fixed (wrapTest_pr r a e)) w) n) := by
  rw [program_pack]
  intro j hj k
  rw [slot_succ]
  have hs : Serves y a 0 v := ha
  suffices ht : Tracks (Part.some (iter j x k).toNat)
      (fun l => wrapTest r a e (Nat.pair w n,Nat.pair j k,pref y l)) by
    exact (fixed_ok (wrapTest_pr r a e)).answer
      (fun _ _ hu => Part.mem_some_iff.mp (ht.sound hu))
      (ht.full (Part.mem_some_iff.mpr rfl)).get
  simp only [wrapTest,Nat.unpair_pair]
  by_cases h : j = 0
  · subst j
    simp only [iter_zero,ite_true]
    rw [← Part.eq_some_iff.mpr (he k)]
    exact sim_tracks y e k
  · simp only [ite_eq_right h]
    have hk := hw j hj (reindex r j k)
    rw [slot_succ,hr.changed h] at hk
    rw [← Part.eq_some_iff.mpr hk]
    exact hs.track _ _

theorem transport {x u y v : Tape} (hu : Red x u) (hv : Red v y) (hx : Red x y) :
    ∃ C, ∀ n b, Eligible u v n b → Eligible x y n (b+C) := by
  obtain ⟨r,hr⟩ := (red_iff _ _).mp hu
  obtain ⟨a,ha⟩ := (red_iff _ _).mp hv
  obtain ⟨e,he⟩ := (red_iff _ _).mp hx
  refine ⟨fixed (wrapTest_pr r a e) + 1,fun n b h => ?_⟩
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨_,fits_pack _ hw,wrap_correct hr ha he hc⟩

end IUA42

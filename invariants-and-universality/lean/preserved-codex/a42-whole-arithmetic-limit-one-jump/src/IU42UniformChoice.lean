/-
A single oracle program for finite choice, uniform also in the pair
of tapes sharing the specified index for x ≤ₜ y. No common stage of
convergence, winning strategy, or tuple of tower indices is supplied.
-/
import IU42FamilySearch

set_option autoImplicit false
noncomputable section
namespace IUA42

def sweep (f : MatchInput → ℕ) (n : ℕ) (L : List ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i u => f (n,u,L[i]?.getD 0)) t

theorem sweep_correct {x y : Tape} {f : MatchInput → ℕ}
    (hf : ∀ n p q, Correct x y n p ∨ Correct x y n q → Correct x y n (f (n,p,q)))
    (n : ℕ) (L : List ℕ) (t : ℕ) (h : ∃ i < t, Correct x y n (L[i]?.getD 0)) :
    Correct x y n (sweep f n L t) := by
  induction t with
  | zero => obtain ⟨i,hi,_⟩ := h; omega
  | succ t ih =>
    obtain ⟨i,hi,hp⟩ := h
    apply hf n (sweep f n L t) (L[t]?.getD 0)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact Or.inl (ih ⟨i,hlt,hp⟩)
    · exact Or.inr hp

namespace Uniform
variable {Z α : Type} [Primcodable α] {Y X : Z → Tape}

theorem prefixes : Uniform Y (fun z => pref (Y z)) := by
  let a := fun t : ℕ × List ℕ => if t.1 ≤ t.2.length then some (t.2.take t.1) else none
  have ha : Primrec a :=
    Primrec.ite (Primrec.nat_le.comp .fst (Primrec.list_length.comp .snd))
      (Primrec.option_some.comp (Primrec.list_take.comp .fst .snd)) (.const none)
  refine ⟨a,ha,fun z i => ⟨?_,⟨i,?_⟩⟩⟩
  · intro k v hv
    simp only [a,pref_len] at hv
    split at hv
    next h => exact (Option.some.inj hv).symm.trans (pref_take _ h)
    next => contradiction
  · intro k hk
    simp [a,hk,pref_take _ hk]

theorem evidence (Y : Z → Tape) :
    ∃ w : Z → ℕ → ℕ, Uniform (J ∘ Y) w ∧
      ∀ z p q j, Conflict (Y z) p q j → Evidence (Y z) p q j (w z (triple p q j)) := by
  let f := fun z (t : ℕ × ℕ) => bif J (Y z) (probe clashTest_pr t.1)
    then clashTest (t.1,pref (Y z) t.2) else some 0
  have hf : Uniform (J ∘ Y) f :=
    (tape.pre ((probe_pr clashTest_pr).comp .fst)).select
      (((pure .fst).pair (prefixes.jump.pre .snd)).map clashTest_pr) (pure (.const _))
  have ht : ∀ z d, ∃ n v, f z (d,n) = some v := by
    intro z d
    by_cases h : J (Y z) (probe clashTest_pr d) = true
    · simpa only [f,h,Bool.cond_true] using (probe_true clashTest_pr (Y z) d).mp h
    · exact ⟨0,0,by simp [f,Bool.eq_false_iff.mpr h]⟩
  obtain ⟨w,hw,hpos⟩ := hf.takeSome ht
  refine ⟨w,hw,fun z p q j hc => ?_⟩
  obtain ⟨n,hn⟩ := hpos z (triple p q j)
  have he := (clash_iff (Y z) p q j).mpr hc
  unfold clash at he
  simp only [f,he,Bool.cond_true] at hn
  exact test_sound hn

theorem first : Uniform (J ∘ Y) (fun z => pivot (Y z)) := by
  have ht : Primrec (fun z : MatchInput × ℕ => decide (z.1.1 < z.2)) :=
    Primrec.nat_lt.decide.comp (Primrec.fst.comp .fst) .snd
  have hc : Uniform (J ∘ Y) (fun z (t : MatchInput × ℕ) =>
      clash (Y z) t.1.2.1 t.1.2.2 t.2) :=
    tape.pre ((probe_pr clashTest_pr).comp (triple_pr
      (Primrec.fst.comp (Primrec.snd.comp .fst)) (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd))
  have h : Uniform (J ∘ Y) (fun z (t : MatchInput × ℕ) => boundary (Y z) t.1 t.2) :=
    ((pure ht).pair hc).map Primrec.or
  exact h.least (fun z => reaches (Y z))

theorem bit {e : ℕ} (hx : ∀ z, Reads (Y z) e (X z))
    {p q j k : Z → α → ℕ} (hp : Uniform (J ∘ Y) p) (hq : Uniform (J ∘ Y) q)
    (hj : Uniform (J ∘ Y) j) (hk : Uniform (J ∘ Y) k) :
    Uniform (J ∘ Y) fun z i => truth (X z) (Y z) (p z i) (q z i) (j z i) (k z i) := by
  have he := hj.map (Primrec.beq.comp .id (.const 0))
  have hm := (hp.pair hq).map merge_pr
  have hu : Primrec fun z : MatchInput => query z.1 z.2.1 z.2.2 :=
    query_pr .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have hs := (hm.pair (hj.pair hk)).map hu
  exact he.select ((tape.transfer hx).jump.comp hk) (tape.comp hs)

theorem decide {e : ℕ} (hx : ∀ z, Reads (Y z) e (X z))
    {p q j d : Z → α → ℕ} (hp : Uniform (J ∘ Y) p) (hq : Uniform (J ∘ Y) q)
    (hj : Uniform (J ∘ Y) j) (hd : Uniform (J ∘ Y) d) :
    Uniform (J ∘ Y) fun z i => decideAt (X z) (Y z) (p z i) (q z i) (j z i) (d z i) := by
  have hu := hd.map Primrec.unpair
  have hk := hu.map Primrec.fst
  have hv := hu.map (Primrec.fst.comp (Primrec.unpair.comp .snd))
  have ht := (bit hx hp hq hj hk).map (Primrec.dom_bool Bool.toNat)
  exact ((hv.pair ht).map Primrec.beq).select hp hq

theorem duel_family {e : ℕ} (hx : ∀ z, Reads (Y z) e (X z)) {w : Z → ℕ → ℕ}
    (hw : Uniform (J ∘ Y) w) :
    Uniform (J ∘ Y) fun z => duel (X z) (Y z) (w z) := by
  have hp : Uniform (J ∘ Y) fun _ (t : MatchInput) => t.2.1 := pure (Primrec.fst.comp .snd)
  have hq : Uniform (J ∘ Y) fun _ (t : MatchInput) => t.2.2 := pure (Primrec.snd.comp .snd)
  have hj := first (Y := Y)
  have ht : Primrec fun z : MatchInput => triple z.1 z.2.1 z.2.2 :=
    triple_pr .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have hd := hw.comp ((hp.pair (hq.pair hj)).map ht)
  have he := (hj.pair (pure .fst)).map Primrec.nat_le.decide
  exact he.select (decide hx hp hq hj hd) ((hp.pair hq).map merge_pr)

theorem sweep_family {f : Z → MatchInput → ℕ} (hf : Uniform Y f) :
    Uniform Y (fun z (t : ℕ × List ℕ) => sweep (f z) t.1 t.2 t.2.length) := by
  have hs : Primrec fun u : (ℕ × List ℕ) × ℕ × ℕ => (u.1.1,u.2.2,u.1.2[u.2.1]?.getD 0) :=
    (Primrec.fst.comp .fst).pair ((Primrec.snd.comp .snd).pair
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp
        (Primrec.snd.comp .fst) (Primrec.fst.comp .snd)) (.const 0)))
  exact (hf.pre hs).iterate (Primrec.list_length.comp .snd)

theorem choice_family {e : ℕ} (hx : ∀ z, Reads (Y z) e (X z)) :
    ∃ f : Z → ℕ × List ℕ → ℕ, Uniform (J ∘ Y) f ∧
      ∀ z n L, (∃ p ∈ L, Correct (X z) (Y z) n p) → Correct (X z) (Y z) n (f z (n,L)) := by
  obtain ⟨w,hw,hs⟩ := evidence Y
  refine ⟨_,sweep_family (duel_family hx hw),fun z n L h =>
    sweep_correct (fun _ _ _ => duel_right (hs z)) n L L.length ?_⟩
  obtain ⟨p,hp,hc⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  exact ⟨i,hi,by simpa [List.getElem?_eq_getElem hi] using hc⟩

end Uniform

/-- A stronger uniform reading of finite choice. Put e before u and u
before both oracles. The program is total even off the list promise,
provided the fixed reduction e computes x from y. -/
theorem fixed_index_choice (e : ℕ) :
    ∃ u, ∀ x y, Reads y e x → ∀ (n : ℕ) (L : List ℕ), ∃ p,
      phi (J y) u (Encodable.encode (n,L)) = Part.some p ∧
        ((∃ q ∈ L, Correct x y n q) → Correct x y n p) := by
  let Z := {a : Tape × Tape // Reads a.2 e a.1}
  let Y : Z → Tape := fun a => a.val.2
  let X : Z → Tape := fun a => a.val.1
  obtain ⟨f,hf,hg⟩ := Uniform.choice_family (X := X) (Y := Y) (e := e) (fun z => z.property)
  obtain ⟨u,hu⟩ := hf.machine
  exact ⟨u,fun x y h n L => ⟨_,hu ⟨(x,y),h⟩ (n,L),hg ⟨(x,y),h⟩ n L⟩⟩

end IUA42

import IU822Prec

/-!
The join is computable from any common Turing upper bound. A primitive
recursion advances the state (floor(i / 2), i mod 2) one position at a time.
Its correctness is proved by internal induction on the input pair index.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle Code JoinProof
universe u
variable {M : Type u} [L.Structure M]

namespace Merge

def iterateAt (f g a n y : M) : Prop := ∃ p, pairCode a n p ∧ precRun f g p y

theorem iterateAt.zero (h : M ⊨ zf) {f a z v : M} (g : M)
    (pf : partialGraph f) (hz : zero z) (hv : app f a v) :
    iterateAt f g a z v := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨d, hd⟩ := zf_succ h z
  obtain ⟨ha, hnv⟩ := pf.typed hv
  obtain ⟨p, hp⟩ := pairCode_total h ha (zero.nat h hz)
  have gz : graph z z w := ⟨fun i hi => (hz i hi).elim, fun i hi => (hz i hi).elim⟩
  obtain ⟨t, ht, htv, _⟩ := gz.extend h hd ((hw.mem_iff _).mpr hnv)
  exact ⟨p, hp, a, z, z, w, d, t, v, hp, hz, hw, hd, ht, hv, htv, htv,
    fun i hi => (hz i hi).elim⟩

theorem iterateAt.step (h : M ⊨ zf) {f g a n t v y k l : M}
    (pg : partialGraph g) (hr : iterateAt f g a n v) (hnt : succ n t)
    (hk : pairCode n v k) (hl : pairCode a k l) (hy : app g l y) :
    iterateAt f g a t y := by
  obtain ⟨p, hp, b, m, z, w, d, u, c, hp', hz, hw, hd, hu, hf, huc, huv, hs⟩ := hr
  obtain ⟨rfl, rfl⟩ := hp.inj h hp'
  have hdt := zf_succ_unique h hd hnt
  subst d
  obtain ⟨q, hq⟩ := pairCode_total h hp.1 (nat.succ h hp.2.1 hnt)
  obtain ⟨d', hd'⟩ := zf_succ h t
  obtain ⟨u', hu', huy, old⟩ := hu.extend h hd' ((hw.mem_iff _).mpr (pg.typed hy).2)
  refine ⟨q, hq, a, t, z, w, d', u', c, hq, hz, hw, hd', hu', hf,
    old _ _ huc, huy, ?_⟩
  intro i hi
  rcases (hnt i).mp hi with him | rfl
  · obtain ⟨j, x, y', r, s, hij, hu₁, hu₂, hr, hs', hg⟩ := hs i him
    exact ⟨j, x, y', r, s, hij, old _ _ hu₁, old _ _ hu₂, hr, hs', hg⟩
  · exact ⟨t, v, y, k, l, hnt, old _ _ huv, huy, hk, hl, hy⟩

theorem iterateAt.typed {f g a n y : M} (hr : iterateAt f g a n y) :
    nat a ∧ nat n ∧ nat y := by
  obtain ⟨_, hp, _, _, _, _, _, _, _, _, _, hw, _, ht, _, _, hy, _⟩ := hr
  exact ⟨hp.1, hp.2.1, (hw.mem_iff _).mp (app_typed ht hy).2⟩



/-- Primitive recursion with two entries. A zero test uses the first entry
    of the packed parameter and a one test uses the second. -/
theorem select (h : M ⊨ zf) {u : M} {A B C : M → M → Prop}
    (ha : computes u A) (hb : computes u B) (hc : computes u C) :
    ∃ Q, computes u Q ∧ ∀ i a b, A i a → B i b → ∀ z, zero z →
      (C i z → Q i a) ∧ (∀ o, succ z o → C i o → Q i b) := by
  have hparam := (ha.pair h hb).pair h hc
  have ha' : ∀ i a, A i a → nat a := by
    obtain ⟨_, _, p, e⟩ := ha
    exact fun i a hi => (p.typed ((e i a).mpr hi)).2
  have hb' : ∀ i b, B i b → nat b := by
    obtain ⟨_, _, p, e⟩ := hb
    exact fun i b hi => (p.typed ((e i b).mpr hi)).2
  obtain ⟨f, hf, pf, ef⟩ := first_computed h u
  obtain ⟨g, hg, pg, eg⟩ := (first_computed h u).comp h (second_computed h u)
  refine ⟨_, hparam.comp h (prec_computed h hf hg pf pg), ?_⟩
  intro i a b hia hib z hz
  obtain ⟨p, hp⟩ := pairCode_total h (ha' i a hia) (hb' i b hib)
  have init := iterateAt.zero h g pf hz ((ef p a).mpr ⟨b, hp⟩)
  constructor
  · intro hi
    obtain ⟨l, hl, hr⟩ := init
    exact ⟨l, ⟨p, z, ⟨a, b, hia, hib, hp⟩, hi, hl⟩, hr⟩
  · intro o ho hio
    obtain ⟨k, hk⟩ := pairCode_total h (zero.nat h hz) (ha' i a hia)
    obtain ⟨l, hl⟩ := pairCode_total h hp.2.2.1 hk.2.2.1
    have hg' := (eg l b).mpr ⟨p, ⟨k, hl⟩, a, hp⟩
    obtain ⟨q, hq, hr⟩ := init.step h pg ho hk hl hg'
    exact ⟨q, ⟨p, o, ⟨a, b, hia, hib, hp⟩, hio, hq⟩, hr⟩

/-- An oracle-computable transition from (n,0) to (n,1) and
    from (n,1) to (n+1,0). -/
theorem transition (h : M ⊨ zf) (u : M) {z o : M} (hz : zero z) (ho : succ z o) :
    ∃ g, recursiveIn g u ∧ partialGraph g ∧
      ∀ n i v k p, pairCode i v k → pairCode z k p →
        (pairCode n z v → ∃ q, pairCode n o q ∧ app g p q) ∧
        (pairCode n o v → ∀ m, succ n m → ∃ q, pairCode m z q ∧ app g p q) := by
  have hnz := zero.nat h hz
  have hno := nat.succ h hnz ho
  have snd := second_computed h u
  have state := snd.comp h snd
  have newIndex := state.comp h (sum_computed h u)
  have oldBit := state.comp h snd
  obtain ⟨Q, hQ, hflip⟩ := select h (const_computed h u hno) (const_computed h u hnz) oldBit
  obtain ⟨g, hg, pg, eg⟩ := newIndex.pair h hQ
  refine ⟨g, hg, pg, ?_⟩
  intro n i v k p hk hp
  have hst : ∃ k', (∃ a, pairCode a k' p) ∧ ∃ b, pairCode b v k' :=
    ⟨k, ⟨z, hp⟩, i, hk⟩
  have hf := hflip p o z ⟨hp.2.2.1, rfl⟩ ⟨hp.2.2.1, rfl⟩ z hz
  constructor
  · intro hv
    obtain ⟨q, hq⟩ := pairCode_total h hv.1 hno
    have hf' := hf.1 ⟨v, hst, n, hv⟩
    exact ⟨q, hq, (eg p q).mpr
      ⟨n, o, ⟨v, hst, n, z, hv, zf_add_zero h hv.1 hz⟩, hf', hq⟩⟩
  · intro hv m hm
    obtain ⟨q, hq⟩ := pairCode_total h (nat.succ h hv.1 hm) hnz
    have hf' := hf.2 o ho ⟨v, hst, n, hv⟩
    have had := zf_add_succ h (zf_add_zero h hv.1 hz) ho hm
    exact ⟨q, hq, (eg p q).mpr ⟨m, z, ⟨v, hst, n, o, hv, had⟩, hf', hq⟩⟩


private theorem d_even_state {α : Type} (f g z n : α) :
    Expressible (M := M) (fun valuation => (∃ e, (∃ v, ((add (valuation n) (valuation n) e) ∧ ((pairCode (valuation n) (valuation z) v) ∧ (∃ p, ((pairCode (valuation z) e p) ∧ (precRun (valuation f) (valuation g) p v)))))))) :=
  (dex (dex (dand (dadd (.inl (.inl n)) (.inl (.inl n)) (.inl (.inr ()))) (dand (dpairCode (.inl (.inl n)) (.inl (.inl z)) (.inr ())) (dex (dand (dpairCode (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inr ())) (dprecRun (.inl (.inl (.inl f))) (.inl (.inl (.inl g))) (.inr ()) (.inl (.inr ())))))))))

private theorem def_even_state (f g z : M) :
    (Set.univ : Set M).Definable₁ L {n | (∃ e, (∃ v, ((add n n e) ∧ ((pairCode n z v) ∧ (∃ p, ((pairCode z e p) ∧ (precRun f g p v)))))))} :=
  parameters (M := M) (n := 3) (k := 1)
    (d_even_state (M := M) (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![f, g, z]


/-- Primitive recursion computes the quotient and remainder in one pass.
    The induction formula asserts existence of an internal trace. -/
theorem split_computed (h : M ⊨ zf) (u : M) {z o : M} (hz : zero z) (ho : succ z o) :
    ∃ Q, computes u Q ∧ ∀ n e, add n n e →
      (∃ v, pairCode n z v ∧ Q e v) ∧
      (∀ i, succ e i → ∃ v, pairCode n o v ∧ Q i v) := by
  have hnz := zero.nat h hz
  obtain ⟨p, hp⟩ := pairCode_total h hnz hnz
  obtain ⟨f, hf, pf, ef⟩ := const_computed h u hp.2.2.1
  obtain ⟨g, hg, pg, step⟩ := transition h u hz ho
  have evens : ∀ n, nat n → ∃ e v, add n n e ∧ pairCode n z v ∧ iterateAt f g z e v := by
    refine zf_induction h (def_even_state f g z) ?_ ?_
    · intro j hj
      have he := zf_zero_unique h hj hz
      subst j
      exact ⟨z, p, zf_add_zero h hnz hz, hp,
        iterateAt.zero h g pf hz ((ef z p).mpr ⟨hnz, rfl⟩)⟩
    · rintro n m _ ⟨e, v, he, hv, hr⟩ hnm
      change iterateAt f g z e v at hr
      obtain ⟨i, hi⟩ := zf_succ h e
      obtain ⟨j, hj⟩ := zf_succ h i
      obtain ⟨k, hk⟩ := pairCode_total h he.nat.2.2 hv.2.2.1
      obtain ⟨l, hl⟩ := pairCode_total h hnz hk.2.2.1
      obtain ⟨v', hv', hg'⟩ := (step n e v k l hk hl).1 hv
      have hr' := hr.step h pg hi hk hl hg'
      obtain ⟨k', hk'⟩ := pairCode_total h hr'.typed.2.1 hv'.2.2.1
      obtain ⟨l', hl'⟩ := pairCode_total h hnz hk'.2.2.1
      obtain ⟨v'', hv'', hg''⟩ := (step n i v' k' l' hk' hl').2 hv' m hnm
      exact ⟨j, v'', dbl_step h he hnm hi hj, hv'', hr'.step h pg hj hk' hl' hg''⟩
  have hcomp := ((const_computed h u hnz).pair h (id_computed h u)).comp h
    (prec_computed h hf hg pf pg)
  refine ⟨_, hcomp, ?_⟩
  intro n e he
  obtain ⟨e', v, he', hv, hr⟩ := evens n he.nat.1
  have heq := zf_add_unique h he he'
  subst e'
  constructor
  · obtain ⟨k, hk, hr'⟩ := hr
    exact ⟨v, hv, k, ⟨z, e, ⟨he.nat.2.2, rfl⟩, ⟨he.nat.2.2, rfl⟩, hk⟩, hr'⟩
  · intro i hi
    obtain ⟨k, hk⟩ := pairCode_total h he.nat.2.2 hv.2.2.1
    obtain ⟨l, hl⟩ := pairCode_total h hnz hk.2.2.1
    obtain ⟨v', hv', hg'⟩ := (step n e v k l hk hl).1 hv
    obtain ⟨t, ht, hr'⟩ := hr.step h pg hi hk hl hg'
    exact ⟨v', hv', t, ⟨z, i, ⟨ht.2.1, rfl⟩, ⟨ht.2.1, rfl⟩, ht⟩, hr'⟩



theorem read_exists {j n : M} (hj : binary j) (hn : nat n) : ∃ b, app j n b := by
  obtain ⟨_, _, hw, _, hg⟩ := hj
  exact (hg.2 _ ((hw.mem_iff _).mpr hn)).exists

theorem total_computed (h : M ⊨ zf) {x j : M} (hx : binary x) (hj : binary j)
    {R : M → M → Prop} (hc : computes x R) (hs : ∀ i b, app j i b → R i b) :
    turingLe j x := by
  have hp := hc
  obtain ⟨_, _, pf, ef⟩ := hp
  refine computes.turingLe h hx hj (hc.congr ?_)
  intro i b
  refine ⟨fun hr => ?_, hs i b⟩
  have hb := (ef i b).mpr hr
  obtain ⟨v, hv⟩ := read_exists hj (pf.typed hb).1
  have he := pf.2 _ _ _ ((ef _ _).mpr (hs i v hv)) hb
  exact he ▸ hv

end Merge
open Merge

theorem interleave.le (h : M ⊨ zf) {j a b x : M} (hj : interleave j a b)
    (ha : turingLe a x) (hb : turingLe b x) : turingLe j x := by
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h z
  obtain ⟨Q, hQ, hsplit⟩ := split_computed h x hz ho
  have hindex := hQ.comp h (first_computed h x)
  have hflag := hQ.comp h (second_computed h x)
  have ca : computes x (app a) := ⟨a, ha.2.2, binary_partialGraph h ha.1, fun _ _ => Iff.rfl⟩
  have cb : computes x (app b) := ⟨b, hb.2.2, binary_partialGraph h hb.1, fun _ _ => Iff.rfl⟩
  obtain ⟨R, hR, hselect⟩ := Merge.select h (hindex.comp h ca) (hindex.comp h cb) hflag
  refine total_computed h ha.2.1 hj.1 hR ?_
  intro i y hy
  have hi := ((binary_partialGraph h hj.1).typed hy).1
  have hr := (hj.read h hi y).mp hy
  obtain ⟨n, ⟨e, he, hs⟩, _⟩ := position_unique h hi
  rcases hs with heq | hs
  · subst i
    have hay := (even_read h he a b y).mp hr
    obtain ⟨v, hv, hq⟩ := (hsplit n e he).1
    obtain ⟨w, hbw⟩ := read_exists hb.1 he.nat.1
    exact (hselect e y w ⟨n, ⟨v, hq, z, hv⟩, hay⟩ ⟨n, ⟨v, hq, z, hv⟩, hbw⟩ z hz).1
      ⟨v, hq, n, hv⟩
  · have hby := (odd_read h he hs a b y).mp hr
    obtain ⟨v, hv, hq⟩ := (hsplit n e he).2 i hs
    obtain ⟨w, haw⟩ := read_exists ha.1 he.nat.1
    exact (hselect i w y ⟨n, ⟨v, hq, o, hv⟩, haw⟩ ⟨n, ⟨v, hq, o, hv⟩, hby⟩ z hz).2
      o ho ⟨v, hq, n, hv⟩

theorem interleave.computes_iff (h : M ⊨ zf) {j a b : M} (hj : interleave j a b)
    (x : M) : turingLe j x ↔ turingLe a x ∧ turingLe b x :=
  ⟨fun hu => ⟨(hj.left h).trans hu, (hj.right h).trans hu⟩, fun hu => hj.le h hu.1 hu.2⟩

theorem degree.aboveJoin_iff (h : M ⊨ zf) {d : M} (hd : degree d) (a b : M) :
    aboveJoin d a b ↔ above d a ∧ above d b := by
  refine ⟨fun hj => hj.components h, ?_⟩
  rintro ⟨⟨x, hx, ha⟩, hb⟩
  have hbx := ((hd.representative hx).above_iff b).mp hb
  obtain ⟨j, hj⟩ := zf_interleave h ha.1 hbx.1
  exact ⟨j, hj, x, hx, hj.le h ha hbx⟩

end IU822Internal

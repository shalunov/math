import IU822Search
import IU822Decode

/-!
Computably normalize natural-valued columns to binary columns. The primitive
recursion starts at zero and writes one at every successor. Its totality
uses first-order induction over the model's naturals.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle Code
universe u
variable {M : Type u} [L.Structure M]

namespace Normalize

def successful (f g z n : M) : Prop :=
  ∃ p b, pairCode z n p ∧ precRun f g p b ∧ bit b ∧ (zero b ↔ zero n)

theorem dsuccessful {α : Type} (f g z n : α) :
    Expressible (M := M) (fun valuation => successful (valuation f) (valuation g) (valuation z) (valuation n)) :=
  dex (dex (dand (dpairCode (.inl (.inl z)) (.inl (.inl n)) (.inl (.inr ()))) (dand (dprecRun (.inl (.inl f)) (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dand (dbit (.inr ())) (diff (dzero (.inr ())) (dzero (.inl (.inl n))))))))

theorem total (h : M ⊨ zf) {f g z o n : M}
    (hz : zero z) (ho : succ z o)
    (hf : app f z z) (hg : ∀ l, nat l → app g l o) (hn : nat n) :
    successful f g z n := by
  have hd : (Set.univ : Set M).Definable₁ L {i | successful f g z i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dsuccessful (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![f,g,z]
  have zn := hz.nat h
  have onat := zn.succ h ho
  refine zf_induction h hd ?_ ?_ n hn
  · intro e he
    have ez := zf_zero_unique h he hz
    subst e
    obtain ⟨w, hw⟩ := zf_omega h
    obtain ⟨p, hp⟩ := pairCode_total h zn zn
    have ge : graph z z w :=
      ⟨fun q hq => (hz q hq).elim, fun i hi => (hz i hi).elim⟩
    obtain ⟨t, gt, ht, _⟩ := ge.extend h ho ((hw.mem_iff z).mpr zn)
    exact ⟨p, z, hp, ⟨z, z, z, w, o, t, z, hp, hz, hw, ho, gt, hf, ht, ht,
      fun i hi => (hz i hi).elim⟩, .inl hz, Iff.rfl⟩
  · rintro i j ni ⟨p, b, hp, hrun, _, _⟩ hs
    obtain ⟨a, m, e, w, d, t, v, hp', he, hw, hd', gt, hfa, ht0, htb, hstep⟩ := hrun
    obtain ⟨rfl, rfl⟩ := hp.inj h hp'
    have ed := zf_succ_unique h hd' hs
    subst d
    obtain ⟨q, hq⟩ := pairCode_total h zn (ni.succ h hs)
    obtain ⟨D, hD⟩ := zf_succ h j
    obtain ⟨T, gT, hTo, keep⟩ := gt.extend h hD ((hw.mem_iff o).mpr onat)
    refine ⟨q, o, hq, ⟨_, j, e, w, D, T, v, hq, he, hw, hD, gT, hfa,
      keep _ _ ht0, hTo, ?_⟩, .inr ⟨_, hz, ho⟩,
      fun he' => (he' _ ho.self).elim, fun he' => (he' _ hs.self).elim⟩
    intro r hr
    rcases (hs r).mp hr with hri | eri
    · obtain ⟨l, u, v', k, m', hl, hu, hv, hk, hm, hgm⟩ := hstep r hri
      exact ⟨l, u, v', k, m', hl, keep _ _ hu, keep _ _ hv, hk, hm, hgm⟩
    · subst r
      obtain ⟨k, hk⟩ := pairCode_total h ni ((hw.mem_iff b).mp (app_typed gt htb).2)
      obtain ⟨l, hl⟩ := pairCode_total h zn hk.2.2.1
      exact ⟨j, b, o, k, l, hs, keep _ _ htb, hTo, hk, hl, hg l hl.2.2.1⟩

end Normalize

/-- If a column of naturals computed in x has the indicated zero/nonzero bits,
then the actual binary graph a is computable in x. -/
theorem normalized_read (h : M ⊨ zf) {x a : M} (hx : binary x) (ha : binary a)
    {R : M → M → Prop} (hc : Oracle.computes x R)
    (he : ∀ i, nat i → ∃ b u, app a i b ∧ R i u ∧ (zero b ↔ zero u)) :
    turingLe a x := by
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h z
  have zn := zero.nat h hz
  have onat := zn.succ h ho
  have zc := const_computed h x zn
  obtain ⟨f, rf, pf, ef⟩ := id zc
  obtain ⟨g, rg, pg, eg⟩ := const_computed h x onat
  have prec := prec_computed h rf rg pf pg
  obtain ⟨t, rt, pt, et⟩ := (zc.pair h hc).comp h prec
  obtain ⟨_, _, _, ht, ga⟩ := id ha
  obtain ⟨_, _, pr, er⟩ := hc
  have joint : ∀ i, nat i → ∃ b, app a i b ∧ app t i b := by
    intro i hi
    obtain ⟨b, u, hb, hu, hzbu⟩ := he i hi
    have un := (pr.typed ((er i u).mpr hu)).2
    have hfb := (ef z z).mpr ⟨zn, rfl⟩
    have hgb : ∀ l, nat l → app g l o := fun l hl => (eg l o).mpr ⟨hl, rfl⟩
    obtain ⟨p, y, hp, hrun, hy, hzy⟩ := Normalize.total h hz ho hfb hgb un
    have ey := bit.eq h ((ht b).mp (app_typed ga hb).2) hy (hzbu.trans hzy.symm)
    subst y
    exact ⟨b, hb, (et i b).mpr ⟨p, ⟨z, u, ⟨hi, rfl⟩, hu, hp⟩, hrun⟩⟩
  refine computes.turingLe h hx ha ⟨t, rt, pt, fun i b => ⟨?_, ?_⟩⟩
  · intro hb
    obtain ⟨u, hau, htu⟩ := joint i (pt.typed hb).1
    exact pt.2 i u b htu hb ▸ hau
  · intro hb
    obtain ⟨u, hau, htu⟩ := joint i ((binary_partialGraph h ha).typed hb).1
    exact app_unique ga hau hb ▸ htu

/-- The quantifiers on the indices need not be externally standard. -/
theorem decode.normalized_column (h : M ⊨ zf) {z y x a : M}
    (hy : decode z y) (hx : binary x) (ha : binary a)
    {R : M → M → Prop} (hc : computes x R)
    (hr : ∀ i, nat i → ∃ j, (∀ b, app y j b ↔ app a i b) ∧ ∀ u, app z j u → R i u) :
    turingLe a x := by
  refine normalized_read h hx ha hc (fun i hi => ?_)
  obtain ⟨_, _, hw, _, ga⟩ := ha
  obtain ⟨b, hb, _⟩ := ga.2 i ((hw.mem_iff i).mpr hi)
  obtain ⟨j, hj, hraw⟩ := hr i hi
  obtain ⟨_, _, u, hu, he⟩ := (hy.2 j b).mp ((hj b).mpr hb)
  exact ⟨b, u, hb, hraw u hu, he⟩

theorem decode.normalized_even (h : M ⊨ zf) {z y x a : M}
    (hy : decode z y) (hx : binary x) (ha : binary a)
    (hc : computes x (fun i u => ∃ j, add i i j ∧ app z j u))
    (hr : ∀ i, nat i → ∃ j, add i i j ∧ ∀ b, app y j b ↔ app a i b) :
    turingLe a x := by
  refine hy.normalized_column h hx ha hc (fun i hi => ?_)
  obtain ⟨j, hj, he⟩ := hr i hi
  exact ⟨j, he, fun _ hu => ⟨j, hj, hu⟩⟩

theorem decode.normalized_odd (h : M ⊨ zf) {z y x a : M}
    (hy : decode z y) (hx : binary x) (ha : binary a)
    (hc : computes x (fun i u => ∃ j k, add i i j ∧ succ j k ∧ app z k u))
    (hr : ∀ i, nat i → ∃ j k, add i i j ∧ succ j k ∧ ∀ b, app y k b ↔ app a i b) :
    turingLe a x := by
  refine hy.normalized_column h hx ha hc (fun i hi => ?_)
  obtain ⟨j, k, hj, hk, he⟩ := hr i hi
  exact ⟨k, he, fun _ hu => ⟨j, k, hj, hk, hu⟩⟩

end IU822Internal

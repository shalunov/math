import IU822Sim

/-!
An open lookup consists of two binary columns at each paired input and prefix.
Zero on the first column announces a defined value on the second. We search
over all internal lengths, including nonstandard ones.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle StrategyCoding
universe u
variable {M : Type u} [L.Structure M]

def openHit (c r i b : M) : Prop :=
  ∃ n p k v e o z, nat n ∧ prefixOf r p n ∧ enc p k ∧ pairCode i k v ∧
    add v v e ∧ succ e o ∧ zero z ∧ app c e z ∧ app c o b

theorem Code.dopenHit {α : Type} (c r i b : α) :
    Expressible (M := M) (fun valuation => openHit (valuation c) (valuation r) (valuation i) (valuation b)) :=
  dex (dex (dex (dex (dex (dex (dex (dand (dnat (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl r))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (denc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inl i))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dadd (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dsucc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dzero (.inr ())) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl c))))))) (.inl (.inl (.inr ()))) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl c))))))) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inl b))))))))))))))))))))))

namespace OpenRead
open Sim

theorem prefix_trace (h : M ⊨ zf) {r n : M} (hr : baire r) (hn : nat n) :
    ∃ w d f, omega w ∧ succ n d ∧ graph f d w ∧
      ∀ i k, mem i d → (app f i k ↔ prefixCode r i k) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨d, hd⟩ := zf_succ h n
  have hdef : (Set.univ : Set M).Definable₂ L
      {p | ∃ k, orderedPair p.2 p.1 k ∧ prefixCode r p.1 k} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (dprefixCode (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
          (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![r]
  obtain ⟨f, gf, eq⟩ := CodeChoice.replaceGraph h d w (prefixCode r) hdef
    (fun i hi => prefixCode_total h hr ((hn.succ h hd).mem_nat h i hi))
    (fun _ k _ hk => (hw.mem_iff k).mpr hk.nat)
  exact ⟨w, d, f, hw, hd, gf, eq⟩

def prefixStep (r : M) : Rel M := advance stepK (after stepN (app r))

theorem prefix_recursion (h : M ⊨ zf) {r z f g n p k : M}
    (hr : baire r) (hz : zero z) (hf : app f z z)
    (hg : ∀ i v, app g i v ↔ prefixStep r i v)
    (hp : pairCode z n p) (hk : prefixCode r n k) : precRun f g p k := by
  have hn := hp.2.1
  obtain ⟨w, d, t, hw, hd, gt, eq⟩ := prefix_trace h hr hn
  have hz' := (hd z).mpr (zero_le h hn z hz)
  have h0 := (eq z z hz').mpr (prefixCode_zero h hr hz)
  refine ⟨z, n, z, w, d, t, z, hp, hz, hw, hd, gt, hf, h0, (eq n k hd.self).mpr hk, ?_⟩
  intro i hi
  have hin := hn.mem_nat h i hi
  obtain ⟨j, hj⟩ := zf_succ h i
  obtain ⟨b, hb, _⟩ := prefixCode_total h hr hin
  obtain ⟨l, hl⟩ := pairCode_total h hin hb.nat
  obtain ⟨q, hq⟩ := pairCode_total h hp.1 hl.2.2.1
  obtain ⟨_, hω, gr⟩ := id hr
  obtain ⟨a, ha, _⟩ := gr.2 i ((hω.mem_iff i).mpr hin)
  obtain ⟨u, v, b', hu, hv, hb', hk'⟩ := prefixCode_step h hr hj hb ha
  refine ⟨j, b, b', l, q, hj, (eq i b ((hd i).mpr (.inl hi))).mpr hb,
    (eq j b' ((hd j).mpr (succ_le h hn i j hi hj))).mpr hk', hl, hq, (hg q b').mpr ?_⟩
  exact nextCode (K := stepK) (O := after stepN (app r)) (inputK hl hq)
    ⟨i, inputN hl hq, ha⟩ hj hu hv hb'

theorem prefix_computed (h : M ⊨ zf) {j r : M} (hr : turingLe r j) :
    computes j (prefixCode r) := by
  obtain ⟨z, hz⟩ := zf_empty h
  have hzn := zero.nat h hz
  have cr : computes j (app r) :=
    ⟨r, hr.2.2, binary_partialGraph h hr.1, fun _ _ => Iff.rfl⟩
  have cn : computes j stepN := (second_computed h j).comp h (first_computed h j)
  have ck : computes j stepK := (second_computed h j).comp h (second_computed h j)
  have cs : computes j (prefixStep r) := advance_comp h ck (cn.comp h cr)
  obtain ⟨f, rf, pf, ef⟩ := const_computed h j hzn
  obtain ⟨g, rg, pg, eg⟩ := cs
  obtain ⟨F, rF, pF, eF⟩ :=
    (column_computed h j hzn).comp h (prec_computed h rf rg pf pg)
  have hr' := hr.1.baire h
  have get : ∀ n k, prefixCode r n k → app F n k := by
    intro n k hk
    obtain ⟨p, hp⟩ := pairCode_total h hzn hk.index
    exact (eF n k).mpr ⟨p, hp, prefix_recursion h hr' hz ((ef _ _).mpr ⟨hzn, rfl⟩) eg hp hk⟩
  refine ⟨F, rF, pF, fun n k => ⟨fun hn => ?_, get n k⟩⟩
  obtain ⟨l, hl, _⟩ := prefixCode_total h hr' (pF.typed hn).1
  exact pF.2 n l k (get n l hl) hn ▸ hl


def compareAt (m n : M) : Prop := mem n m ∨ n = m ∨ mem m n

def testAt (f i n : M) : Prop :=
  ∃ q z, pairCode i n q ∧ app f q z ∧ zero z

def firstTest (f i n : M) : Prop := testAt f i n ∧ ∀ m, mem m n → ¬testAt f i m

def searchGraph (f q : M) : Prop :=
  ∃ i n, orderedPair q i n ∧ firstTest f i n

theorem dcompareAt {α : Type} (m n : α) :
    Expressible (M := M) (fun valuation => compareAt (valuation m) (valuation n)) :=
  dor (dmem n m) (dor (deq n m) (dmem m n))

theorem dtestAt {α : Type} (f i n : α) :
    Expressible (M := M) (fun valuation => testAt (valuation f) (valuation i) (valuation n)) :=
  dex (dex (dand (dpairCode (.inl (.inl i)) (.inl (.inl n)) (.inl (.inr ()))) (dand (dapp (.inl (.inl f)) (.inl (.inr ())) (.inr ())) (dzero (.inr ())))))

theorem dfirstTest {α : Type} (f i n : α) :
    Expressible (M := M) (fun valuation => firstTest (valuation f) (valuation i) (valuation n)) :=
  dand (dtestAt f i n) (dall (dimp (dmem (.inr ()) (.inl n)) (dnot (dtestAt (.inl f) (.inl i) (.inr ())))))

theorem dsearchGraph {α : Type} (f q : α) :
    Expressible (M := M) (fun valuation => searchGraph (valuation f) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dfirstTest (.inl (.inl f)) (.inl (.inr ())) (.inr ()))))

theorem compare_nat (h : M ⊨ zf) {m n : M} (hm : nat m) (hn : nat n) :
    compareAt m n := by
  have hd : (Set.univ : Set M).Definable₁ L {i | compareAt m i} :=
    parameters (M := M) (n := 1) (k := 1)
      (dcompareAt (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![m]
  refine zf_induction h hd ?_ ?_ n hn
  · intro z hz
    exact (zero_le h hm z hz).imp id Or.inl
  · rintro i j _ (hi | hi | hi) hs
    · exact (succ_le h hm i j hi hs).imp id Or.inl
    · exact Or.inr (Or.inr ((hs m).mpr (.inr hi.symm)))
    · exact Or.inr (Or.inr ((hs m).mpr (.inl hi)))

theorem testAt.typed {f i n : M} (ht : testAt f i n) : nat i ∧ nat n := by
  obtain ⟨_, _, hp, _⟩ := ht
  exact ⟨hp.1, hp.2.1⟩

theorem firstTest.exists (h : M ⊨ zf) {f i n : M} (ht : testAt f i n) :
    ∃ m, firstTest f i m := by
  obtain ⟨w, hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₁ L {k | testAt f i k} :=
    parameters (M := M) (n := 2) (k := 1)
      (dtestAt (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![f,i]
  obtain ⟨D, hD⟩ := zf_separation h w hd
  have hmem {m : M} (hm : testAt f i m) : mem m D :=
    (hD m).mpr ⟨(hw.mem_iff m).mpr hm.typed.2, hm⟩
  obtain ⟨m, hm, hmin⟩ := zf_foundation h D ⟨n, hmem ht⟩
  exact ⟨m, ((hD m).mp hm).2, fun _ he hg => hmin _ he (hmem hg)⟩

theorem firstTest.unique (h : M ⊨ zf) {f i n m : M} (hn : firstTest f i n)
    (hm : firstTest f i m) : n = m := by
  rcases compare_nat h hm.1.typed.2 hn.1.typed.2 with he | he | he
  · exact (hm.2 n he hn.1).elim
  · exact he
  · exact (hn.2 m he hm.1).elim

/-- Internal trace of all tested values below the internal length l. -/
theorem mk_trace (h : M ⊨ zf) {f i l w : M} (pf : partialGraph f)
    (ht : ∀ p, nat p → ∃ y, app f p y) (hi : nat i) (hl : nat l) (hw : omega w) :
    ∃ t, graph t l w ∧ ∀ n z, app t n z ↔ indexTrace f i l n z := by
  have hd : (Set.univ : Set M).Definable₁ L {q | traceGraph f i l q} :=
    parameters (M := M) (n := 3) (k := 1)
      (dtraceGraph (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![f,i,l]
  have typ : ∀ n z, indexTrace f i l n z → nat n ∧ nat z := by
    rintro _ _ ⟨_, _, hp, hz⟩
    exact ⟨hp.2.1, (pf.typed hz).2⟩
  have hu : ∀ n y z, indexTrace f i l n y → indexTrace f i l n z → y = z := by
    rintro n y z ⟨_, p, hp, hpy⟩ ⟨_, q, hq, hqz⟩
    have eq := hp.unique h hq
    subst q
    exact pf.2 p y z hpy hqz
  obtain ⟨t, pt, et⟩ := make_graph h (indexTrace f i l) hd typ hu
  refine ⟨t, ⟨?_, ?_⟩, et⟩
  · intro q hq
    obtain ⟨n, z, _, hnz, hip⟩ := pt.1 q hq
    have hnl := ((et n z).mp ⟨q, hip, hq⟩).1
    exact ⟨n, z, hnl, (hw.mem_iff z).mpr hnz, hip⟩
  · intro n hn
    obtain ⟨p, hp⟩ := pairCode_total h hi (hl.mem_nat h n hn)
    obtain ⟨z, hpz⟩ := ht p hp.2.2.1
    have hnz := (et n z).mpr ⟨hn, p, hp, hpz⟩
    exact ⟨z, hnz, fun y hy => pt.2 n y z hy hnz⟩

theorem searchRun_iff (h : M ⊨ zf) {f : M} (pf : partialGraph f)
    (ht : ∀ p, nat p → ∃ y, app f p y) (i n : M) :
    searchRun f i n ↔ firstTest f i n := by
  constructor
  · rintro ⟨l, w, t, z, hl, hw, gt, hz, htn, he, hmin⟩
    obtain ⟨p, v, hp, hfv, htv⟩ := he n hl.self
    have ev := app_unique gt htv htn
    subst v
    refine ⟨⟨p, z, hp, hfv, hz⟩, ?_⟩
    rintro m hm ⟨q, a, hq, hqa, ha⟩
    obtain ⟨q', b, hq', hqb, htb⟩ := he m ((hl m).mpr (.inl hm))
    have eq := hq.unique h hq'
    subst q'
    have eb := pf.2 _ _ _ hqb hqa
    have ea := zf_zero_unique h ha hz
    subst b a
    exact hmin m hm htb
  · rintro ⟨⟨p, z, hp, hfp, hz⟩, hmin⟩
    obtain ⟨w, hw⟩ := zf_omega h
    obtain ⟨l, hl⟩ := zf_succ h n
    obtain ⟨t, gt, et⟩ := mk_trace h pf ht hp.1 (hp.2.1.succ h hl) hw
    refine ⟨l, w, t, z, hl, hw, gt, hz, (et n z).mpr ⟨hl.self, p, hp, hfp⟩, ?_, ?_⟩
    · intro m hm
      obtain ⟨v, hv, _⟩ := gt.2 m hm
      obtain ⟨_, q, hq, hqv⟩ := (et m v).mp hv
      exact ⟨q, v, hq, hqv, hv⟩
    · intro m hm hmz
      obtain ⟨_, q, hq, hqz⟩ := (et m z).mp hmz
      exact hmin m hm ⟨q, z, hq, hqz, hz⟩

theorem first_computation (h : M ⊨ zf) {j f : M} (rf : recursiveIn f j)
    (pf : partialGraph f) (ht : ∀ p, nat p → ∃ y, app f p y) :
    computes j (firstTest f) := by
  have hd : (Set.univ : Set M).Definable₁ L {p | searchGraph f p} :=
    parameters (M := M) (n := 1) (k := 1)
      (dsearchGraph (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![f]
  obtain ⟨g, pg, eg⟩ := make_graph h (firstTest f) hd
    (fun _ _ hh => hh.1.typed) (fun _ _ _ => firstTest.unique h)
  have gg : realizes g (searchRun f) :=
    ⟨pg, fun i n _ _ => (eg i n).trans (searchRun_iff h pf ht i n).symm⟩
  exact ⟨g, search_recursiveIn gg pf rf, pg, eg⟩

def address (r : M) : Rel M := Sim.zip fstR (after sndR (prefixCode r))

def flag (c r : M) : Rel M :=
  after (after (address r) (fun v e => add v v e)) (app c)

def value (c r : M) : Rel M :=
  after (after (address r) (fun v o => ∃ e, add v v e ∧ succ e o)) (app c)

theorem compute_columns (h : M ⊨ zf) {j c r : M} (hj : interleave j c r) :
    computes j (flag c r) ∧ computes j (value c r) := by
  have cc : computes j (app c) :=
    ⟨c, (hj.left h).2.2, binary_partialGraph h hj.2.1, fun _ _ => Iff.rfl⟩
  have addr : computes j (address r) :=
    (first_computed h j).pair h ((second_computed h j).comp h (prefix_computed h (hj.right h)))
  exact ⟨(addr.comp h (double_computed h j)).comp h cc,
    (addr.comp h (odd_computed h j)).comp h cc⟩

theorem address_iff (h : M ⊨ zf) {i n p r v : M} (hp : pairCode i n p) :
    address r p v ↔ ∃ k, prefixCode r n k ∧ pairCode i k v := by
  constructor
  · rintro ⟨a, k, ⟨b, hab⟩, ⟨m, ⟨c, hcm⟩, hk⟩, hv⟩
    have ea := (hp.inj h hab).1
    have em := (hp.inj h hcm).2
    subst a m
    exact ⟨k, hk, hv⟩
  · rintro ⟨k, hk, hv⟩
    exact ⟨i, k, ⟨n, hp⟩, ⟨n, ⟨i, hp⟩, hk⟩, hv⟩

theorem flag_total (h : M ⊨ zf) {c r : M} (hc : binary c) (hr : binary r)
    (p : M) (hp : nat p) : ∃ y, flag c r p y := by
  obtain ⟨i, n, hp'⟩ := pairCode_surj h hp
  obtain ⟨k, hk, _⟩ := prefixCode_total h (hr.baire h) hp'.2.1
  obtain ⟨v, hv⟩ := pairCode_total h hp'.1 hk.nat
  obtain ⟨e, he⟩ := zf_add h hv.2.2.1 hv.2.2.1
  obtain ⟨_, _, hw, _, gc⟩ := hc
  obtain ⟨y, hy, _⟩ := gc.2 e ((hw.mem_iff e).mpr he.nat.2.2)
  exact ⟨y, e, ⟨v, (address_iff h hp').mpr ⟨k, hk, hv⟩, he⟩, hy⟩

theorem hit_test (h : M ⊨ zf) {c r f i b : M}
    (ef : ∀ p y, app f p y ↔ flag c r p y) (hh : openHit c r i b) :
    ∃ n, testAt f i n := by
  obtain ⟨n, a, k, v, e, _, z, hn, ha, hk, hv, he, _, hz, hce, _⟩ := hh
  obtain ⟨p, hp⟩ := pairCode_total h hv.1 hn
  refine ⟨n, p, z, hp, (ef p z).mpr ?_, hz⟩
  exact ⟨e, ⟨v, (address_iff h hp).mpr ⟨k, ⟨a, ha, hk⟩, hv⟩, he⟩, hce⟩

theorem test_hit (h : M ⊨ zf) {c r f i n : M} (hc : binary c)
    (ef : ∀ p y, app f p y ↔ flag c r p y) (ht : testAt f i n) :
    ∃ p b, pairCode i n p ∧ openHit c r i b ∧ value c r p b := by
  obtain ⟨p, z, hp, hf, hz⟩ := ht
  obtain ⟨e, ⟨v, ha, he⟩, hce⟩ := (ef p z).mp hf
  obtain ⟨k, ⟨a, hpa, hk⟩, hv⟩ := (address_iff h hp).mp ha
  obtain ⟨o, ho⟩ := zf_succ h e
  obtain ⟨_, _, hw, _, gc⟩ := hc
  obtain ⟨b, hb, _⟩ := gc.2 o ((hw.mem_iff o).mpr (he.nat.2.2.succ h ho))
  exact ⟨p, b, hp, ⟨n, a, k, v, e, o, z, hp.2.1, hpa, hk, hv, he, ho, hz, hce, hb⟩,
    o, ⟨v, ha, e, he, ho⟩, hb⟩

end OpenRead
open OpenRead

/-- One real suffices for all the bits on the lookup domain. Every bit has
at least one successful prefix, and all successes agree with the output. -/
theorem open_lookup (h : M ⊨ zf) {c r w j : M}
    (hj : interleave j c r) (hw : binary w)
    (ht : ∀ i, nat i → ∃ b, openHit c r i b)
    (hs : ∀ i b, openHit c r i b → app w i b) : turingLe w j := by
  obtain ⟨⟨f, rf, pf, ef⟩, cv⟩ := compute_columns h hj
  have total : ∀ p, nat p → ∃ y, app f p y := by
    intro p hp
    obtain ⟨y, hy⟩ := flag_total h hj.2.1 hj.2.2.1 p hp
    exact ⟨y, (ef p y).mpr hy⟩
  have locate := first_computation h rf pf total
  have read := ((id_computed h j).pair h locate).comp h cv
  refine normalized_read h hj.1 hw read (fun i hi => ?_)
  obtain ⟨b, hb⟩ := ht i hi
  obtain ⟨n, hn⟩ := hit_test h ef hb
  obtain ⟨m, hm⟩ := firstTest.exists h hn
  obtain ⟨p, y, hp, hy, hv⟩ := test_hit h hj.2.1 ef hm.1
  exact ⟨y, y, hs i y hy, ⟨p, ⟨i, m, ⟨hi, rfl⟩, hm, hp⟩, hv⟩, Iff.rfl⟩

end IU822Internal

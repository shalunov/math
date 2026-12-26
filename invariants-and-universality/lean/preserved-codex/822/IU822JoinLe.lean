import IU822Join
import IU822RealizeDegree

/-! Computation of the two projections of an internal join. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code JoinProof
universe u
variable {M : Type u} [L.Structure M]

namespace Oracle

theorem pairCode_total (h : M ⊨ zf) {a b : M} (ha : nat a) (hb : nat b) :
    ∃ p, pairCode a b p := by
  by_cases hab : mem a b
  · obtain ⟨s, hs⟩ := zf_mul h hb hb
    obtain ⟨p, hp⟩ := zf_add h hs.nat.2.2 ha
    exact ⟨p, ha, hb, hp.nat.2.2, Or.inl ⟨hab, s, hs, hp⟩⟩
  · obtain ⟨s, hs⟩ := zf_mul h ha ha
    obtain ⟨t, ht⟩ := zf_add h hs.nat.2.2 ha
    obtain ⟨p, hp⟩ := zf_add h ht.nat.2.2 hb
    exact ⟨p, ha, hb, hp.nat.2.2, Or.inr ⟨hab, s, t, hs, ht, hp⟩⟩

theorem pairCode.unique (h : M ⊨ zf) {a b p q : M}
    (hp : pairCode a b p) (hq : pairCode a b q) : p = q := by
  rcases hp.2.2.2 with ⟨hab, s, hs, hp'⟩ | ⟨hab, s, t, hs, ht, hp'⟩
  · rcases hq.2.2.2 with ⟨_, u, hu, hq'⟩ | hq'
    · have eq := zf_mul_unique h hs hu
      subst u
      exact zf_add_unique h hp' hq'
    · exact (hq'.1 hab).elim
  · rcases hq.2.2.2 with hq' | ⟨_, u, v, hu, hv, hq'⟩
    · exact (hab hq'.1).elim
    · have eq := zf_mul_unique h hs hu
      subst u
      have eq' := zf_add_unique h ht hv
      subst v
      exact zf_add_unique h hp' hq'

private theorem d_mem_step {α : Type} (i : α) :
    Expressible (M := M) (fun v => (∀ a, (∀ b, ((mem a (v i)) → ((succ a b) → ((mem b (v i)) ∨ (b = (v i)))))))) :=
  (dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl i))) (dimp (dsucc (.inl (.inr ())) (.inr ())) (dor (dmem (.inr ()) (.inl (.inl i))) (deq (.inr ()) (.inl (.inl i))))))))

private theorem def_mem_step :
    (Set.univ : Set M).Definable₁ L {i | (∀ a, (∀ b, ((mem a i) → ((succ a b) → ((mem b i) ∨ (b = i))))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_mem_step (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_add_swap {α : Type} (a b d i : α) :
    Expressible (M := M) (fun v => (∀ x, (∀ y, ((add (v a) (v i) x) → ((add (v d) (v i) y) → (add x (v b) y)))))) :=
  (dall (dall (dimp (dadd (.inl (.inl a)) (.inl (.inl i)) (.inl (.inr ()))) (dimp (dadd (.inl (.inl d)) (.inl (.inl i)) (.inr ())) (dadd (.inl (.inr ())) (.inl (.inl b)) (.inr ()))))))

private theorem def_add_swap (a b d : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, (∀ y, ((add a i x) → ((add d i y) → (add x b y)))))} :=
  parameters (M := M) (n := 3) (k := 1)
    (d_add_swap (M := M) (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![a, b, d]

private theorem d_mul_left {α : Type} (a b i : α) :
    Expressible (M := M) (fun v => (∀ x, (∀ y, ((mul (v a) (v i) x) → ((mul (v b) (v i) y) → (add x (v i) y)))))) :=
  (dall (dall (dimp (dmul (.inl (.inl a)) (.inl (.inl i)) (.inl (.inr ()))) (dimp (dmul (.inl (.inl b)) (.inl (.inl i)) (.inr ())) (dadd (.inl (.inr ())) (.inl (.inl i)) (.inr ()))))))

private theorem def_mul_left (a b : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, (∀ y, ((mul a i x) → ((mul b i y) → (add x i y)))))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_mul_left (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![a, b]

private theorem d_unpair {α : Type} (p : α) :
    Expressible (M := M) (fun v => (∃ a, (∃ b, ((pairCode a b (v p)) ∧ (∀ c, (∀ d, ((pairCode c d (v p)) → ((a = c) ∧ (b = d))))))))) :=
  (dex (dex (dand (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl p))) (dall (dall (dimp (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inl p))))) (dand (deq (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (deq (.inl (.inl (.inr ()))) (.inr ())))))))))

private theorem def_unpair :
    (Set.univ : Set M).Definable₁ L {p | (∃ a, (∃ b, ((pairCode a b p) ∧ (∀ c, (∀ d, ((pairCode c d p) → ((a = c) ∧ (b = d))))))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_unpair (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0


private theorem mem_step (h : M ⊨ zf) {a b i : M} (hi : nat i)
    (hai : mem a i) (hab : succ a b) : mem b i ∨ b = i := by
  refine zf_induction h def_mem_step ?_ ?_ i hi a b hai hab
  · exact fun _ hz u _ hu => (hz u hu).elim
  · intro x y _ ih hs u v hu huv
    rcases (hs u).mp hu with hum | hum
    · exact Or.inl ((hs v).mpr (ih u v hum huv))
    · subst u
      exact Or.inr (zf_succ_unique h huv hs)

private theorem add_swap (h : M ⊨ zf) {a b d i x y : M} (hd : add a b d)
    (hx : add a i x) (hy : add d i y) : add x b y := by
  have ha := hd.nat.1
  have hnd := hd.nat.2.2
  refine zf_induction h (def_add_swap a b d) ?_ ?_ i hx.nat.2.1 x y hx hy
  · intro e he u v hu hv
    rw [zf_add_unique h hu (zf_add_zero h ha he), zf_add_unique h hv (zf_add_zero h hnd he)]
    exact hd
  · intro j k hj ih hs u v hu hv
    obtain ⟨l, hl⟩ := zf_add h ha hj
    obtain ⟨m, hm⟩ := zf_add h hnd hj
    obtain ⟨l', hl'⟩ := zf_succ h l
    obtain ⟨m', hm'⟩ := zf_succ h m
    rw [zf_add_unique h hu (zf_add_succ h hl hs hl'), zf_add_unique h hv (zf_add_succ h hm hs hm')]
    obtain ⟨z, hz⟩ := zf_add h (nat.succ h hl.nat.2.2 hl') hd.nat.2.1
    have hzm := zf_succ_unique h (succ_left h hl' (ih l m hl hm) hz) hm'
    subst z
    exact hz

private theorem mul_left (h : M ⊨ zf) {a b i x y : M}
    (hs : succ a b) (hx : mul a i x) (hy : mul b i y) : add x i y := by
  have ha := hx.nat.1
  have hb := hy.nat.1
  refine zf_induction h (def_mul_left a b) ?_ ?_ i hx.nat.2.1 x y hx hy
  · intro e he u v hu hv
    rw [zf_mul_unique h hu (zf_mul_zero h ha he), zf_mul_unique h hv (zf_mul_zero h hb he)]
    exact zf_add_zero h (zero.nat h he) he
  · intro j k hj ih hjk u v hu hv
    obtain ⟨l, hl⟩ := zf_mul h ha hj
    obtain ⟨m, hm⟩ := zf_mul h hb hj
    obtain ⟨l', hl'⟩ := zf_add h hl.nat.2.2 ha
    obtain ⟨m', hm'⟩ := zf_add h hm.nat.2.2 ha
    obtain ⟨v', hv'⟩ := zf_succ h m'
    rw [zf_mul_unique h hu (zf_mul_succ h hl hjk hl'),
      zf_mul_unique h hv (zf_mul_succ h hm hjk (zf_add_succ h hm' hs hv'))]
    exact zf_add_succ h (add_swap h (ih l m hl hm) hl' hm') hjk hv'

private theorem square_step (h : M ⊨ zf) {i j s t p q : M}
    (hij : succ i j) (hs : mul i i s) (ht : add s i t)
    (hp : add t i p) (hpq : succ p q) : mul j j q := by
  obtain ⟨z, hz⟩ := zf_mul h (nat.succ h hs.nat.1 hij) hs.nat.1
  have hzt := zf_add_unique h (mul_left h hij hs hz) ht
  subst z
  exact zf_mul_succ h hz hij (zf_add_succ h hp hij hpq)



/-- The two sides of the square shell are enumerated consecutively. -/
private def forward (a b c d : M) : Prop :=
  (mem a b ∧ ((succ a b ∧ c = b ∧ zero d) ∨ (succ a c ∧ c ≠ b ∧ d = b))) ∨
  (¬ mem a b ∧ ((a = b ∧ zero c ∧ succ a d) ∨ (a ≠ b ∧ c = a ∧ succ b d)))

private theorem forward_unique (h : M ⊨ zf) {a b c d i j : M}
    (hcd : forward a b c d) (hij : forward a b i j) : c = i ∧ d = j := by
  rcases hcd with ⟨hab, hc⟩ | ⟨hab, hc⟩
  · rcases hij with ⟨_, hi⟩ | hi
    · rcases hc with ⟨hs, rfl, hd⟩ | ⟨hs, hne, rfl⟩ <;>
        rcases hi with ⟨ht, rfl, hj⟩ | ⟨ht, hne', rfl⟩
      · exact ⟨rfl, zf_zero_unique h hd hj⟩
      · exact (hne' (zf_succ_unique h ht hs)).elim
      · exact (hne (zf_succ_unique h hs ht)).elim
      · exact ⟨zf_succ_unique h hs ht, rfl⟩
    · exact (hi.1 hab).elim
  · rcases hij with hi | ⟨_, hi⟩
    · exact (hab hi.1).elim
    · rcases hc with ⟨he, hz, hs⟩ | ⟨hne, he, hs⟩ <;>
        rcases hi with ⟨he', hz', hs'⟩ | ⟨hne', he', hs'⟩
      · exact ⟨zf_zero_unique h hz hz', zf_succ_unique h hs hs'⟩
      · exact (hne' he).elim
      · exact (hne he').elim
      · exact ⟨he.trans he'.symm, zf_succ_unique h hs hs'⟩

private theorem pair_step (h : M ⊨ zf) {a b p q : M} (hp : pairCode a b p)
    (hs : succ p q) : ∃ c d, pairCode c d q ∧ forward a b c d := by
  obtain ⟨ha, hb, hnp, hh⟩ := hp
  have hq := nat.succ h hnp hs
  obtain ⟨z, hz⟩ := zf_empty h
  have hnz := zero.nat h hz
  rcases hh with ⟨hab, s, hsq, hpa⟩ | ⟨hab, s, t, hsq, ht, hpt⟩
  · obtain ⟨c, hc⟩ := zf_succ h a
    have hsum := zf_add_succ h hpa hc hs
    rcases mem_step h hb hab hc with hm | hm
    · exact ⟨c, b, ⟨nat.succ h ha hc, hb, hq, Or.inl ⟨hm, s, hsq, hsum⟩⟩,
        Or.inl ⟨hab, Or.inr ⟨hc, fun he => zf_no_mem_self h b (he ▸ hm), rfl⟩⟩⟩
    · subst c
      exact ⟨b, z, ⟨hb, hnz, hq, Or.inr ⟨hz b, s, q, hsq, hsum, zf_add_zero h hq hz⟩⟩,
        Or.inl ⟨hab, Or.inl ⟨hc, rfl, hz⟩⟩⟩
  · obtain ⟨d, hd⟩ := zf_succ h b
    have hnd := nat.succ h hb hd
    by_cases he : a = b
    · subst a
      have hsq' := square_step h hd hsq ht hpt hs
      have hzd : mem z d := by
        have hbb : zero b ∨ mem z b := by
          have hd' : (Set.univ : Set M).Definable₁ L {x | zero x ∨ mem z x} := by
            have hh : Expressible (M := M) (fun v : Fin 1 ⊕ Fin 1 → M =>
                zero (v (.inr 0)) ∨ mem (v (.inl 0)) (v (.inr 0))) :=
              dor (α := Fin 1 ⊕ Fin 1) (dzero (α := Fin 1 ⊕ Fin 1) (.inr 0)) (dmem (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0))
            exact parameters (n := 1) (k := 1) hh (fun _ => z)
          refine zf_induction h hd' (fun _ he => Or.inl he) ?_ b hb
          intro x y _ ih hxy
          exact Or.inr ((hxy z).mpr (ih.elim (fun he => Or.inr (zf_zero_unique h hz he)) Or.inl))
        exact (hd z).mpr (hbb.elim (fun he => Or.inr (zf_zero_unique h hz he)) Or.inl)
      exact ⟨z, d, ⟨hnz, hnd, hq, Or.inl ⟨hzd, q, hsq', zf_add_zero h hq hz⟩⟩,
        Or.inr ⟨hab, Or.inl ⟨rfl, hz, hd⟩⟩⟩
    · have had : ¬mem a d := fun ha' => ((hd a).mp ha').elim hab he
      exact ⟨a, d, ⟨ha, hnd, hq, Or.inr ⟨had, s, t, hsq, ht, zf_add_succ h hpt hd hs⟩⟩,
        Or.inr ⟨hab, Or.inr ⟨he, rfl, hd⟩⟩⟩



private theorem pair_prev (h : M ⊨ zf) {a b q : M} (hq : pairCode a b q) :
    (zero q ∧ zero a ∧ zero b) ∨
      ∃ c d p, succ p q ∧ pairCode c d p ∧ forward c d a b := by
  obtain ⟨ha, hb, hnq, hh⟩ := hq
  rcases hh with ⟨hab, s, hsq, hqa⟩ | ⟨hab, s, t, hsq, ht, hqt⟩
  · right
    rcases zf_pred h ha with hza | ⟨c, hc, hca⟩
    · have he := zf_add_unique h hqa (zf_add_zero h hsq.nat.2.2 hza)
      subst s
      rcases zf_pred h hb with hzb | ⟨d, hd, hdb⟩
      · exact (hzb a hab).elim
      · obtain ⟨u, hu⟩ := zf_mul h hd hd
        obtain ⟨v, hv⟩ := zf_add h hu.nat.2.2 hd
        obtain ⟨p, hp⟩ := zf_add h hv.nat.2.2 hd
        obtain ⟨z, hz⟩ := zf_succ h p
        have eq := zf_mul_unique h (square_step h hdb hu hv hp hz) hsq
        subst z
        exact ⟨d, d, p, hz, ⟨hd, hd, hp.nat.2.2, Or.inr ⟨zf_no_mem_self h d, u, v, hu, hv, hp⟩⟩,
          Or.inr ⟨zf_no_mem_self h d, Or.inl ⟨rfl, hza, hdb⟩⟩⟩
    · obtain ⟨p, hp⟩ := zf_add h hsq.nat.2.2 hc
      obtain ⟨z, hz⟩ := zf_succ h p
      have eq := zf_add_unique h (zf_add_succ h hp hca hz) hqa
      subst z
      have hcb := nat.transitive h hb a c hab hca.self
      have hn : a ≠ b := fun he => zf_no_mem_self h b (he ▸ hab)
      exact ⟨c, b, p, hz, ⟨hc, hb, hp.nat.2.2, Or.inl ⟨hcb, s, hsq, hp⟩⟩,
        Or.inl ⟨hcb, Or.inr ⟨hca, hn, rfl⟩⟩⟩
  · rcases zf_pred h hb with hzb | ⟨d, hd, hdb⟩
    · have he := zf_add_unique h hqt (zf_add_zero h ht.nat.2.2 hzb)
      subst q
      rcases zf_pred h ha with hza | ⟨c, hc, hca⟩
      · have he' := zf_mul_unique h hsq (zf_mul_zero h ha hza)
        subst s
        have hta := zf_add_unique h ht (zf_add_zero h ha hza)
        subst t
        exact Or.inl ⟨hza, hza, hzb⟩
      · obtain ⟨p, hp⟩ := zf_add h hsq.nat.2.2 hc
        obtain ⟨z, hz⟩ := zf_succ h p
        have eq := zf_add_unique h (zf_add_succ h hp hca hz) ht
        subst z
        exact Or.inr ⟨c, a, p, hz, ⟨hc, ha, hp.nat.2.2, Or.inl ⟨hca.self, s, hsq, hp⟩⟩,
          Or.inl ⟨hca.self, Or.inl ⟨hca, rfl, hzb⟩⟩⟩
    · obtain ⟨p, hp⟩ := zf_add h ht.nat.2.2 hd
      obtain ⟨z, hz⟩ := zf_succ h p
      have eq := zf_add_unique h (zf_add_succ h hp hdb hz) hqt
      subst z
      have had : ¬mem a d := fun hm => hab ((hdb a).mpr (Or.inl hm))
      have hne : a ≠ d := fun he => hab ((hdb a).mpr (Or.inr he))
      exact Or.inr ⟨a, d, p, hz, ⟨ha, hd, hp.nat.2.2, Or.inr ⟨had, s, t, hsq, ht, hp⟩⟩,
        Or.inr ⟨had, Or.inr ⟨hne, rfl, hdb⟩⟩⟩

theorem pairCode_unpair (h : M ⊨ zf) {p : M} (hp : nat p) :
    ∃ a b, pairCode a b p ∧ ∀ c d, pairCode c d p → a = c ∧ b = d := by
  refine zf_induction h def_unpair ?_ ?_ p hp
  · intro z hz
    have hn := zero.nat h hz
    have ha := zf_add_zero h hn hz
    refine ⟨z, z, ⟨hn, hn, hn, Or.inr ⟨hz z, z, z, zf_mul_zero h hn hz, ha, ha⟩⟩, ?_⟩
    intro c d he
    rcases pair_prev h he with ⟨_, hc, hd⟩ | ⟨_, _, q, hq, _⟩
    · exact ⟨zf_zero_unique h hz hc, zf_zero_unique h hz hd⟩
    · exact (hz q hq.self).elim
  · rintro x y _ ⟨a, b, hab, hu⟩ hs
    obtain ⟨i, j, hij, hf⟩ := pair_step h hab hs
    refine ⟨i, j, hij, ?_⟩
    intro c d he
    rcases pair_prev h he with ⟨hz, _⟩ | ⟨r, s, q, hq, hrs, hcd⟩
    · exact (hz x hs.self).elim
    · have eq := succ_injective h hq hs
      subst q
      obtain ⟨rfl, rfl⟩ := hu r s hrs
      exact forward_unique h hf hcd

theorem pairCode_surj (h : M ⊨ zf) {p : M} (hp : nat p) :
    ∃ a b, pairCode a b p := by
  obtain ⟨a, b, hab, _⟩ := pairCode_unpair h hp
  exact ⟨a, b, hab⟩

theorem pairCode.inj (h : M ⊨ zf) {a b c d p : M}
    (hp : pairCode a b p) (hq : pairCode c d p) : a = c ∧ b = d := by
  obtain ⟨_, _, _, hu⟩ := pairCode_unpair h hp.2.2.1
  obtain ⟨rfl, rfl⟩ := hu _ _ hp
  exact hu _ _ hq


private theorem d_first_code {α : Type} (p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ (∃ b, (pairCode j b i)))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dex (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ()))))))))

private theorem def_first_code :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ (∃ b, (pairCode j b i)))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_first_code (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_second_code {α : Type} (p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ (∃ a, (pairCode a j i)))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dex (dpairCode (.inr ()) (.inl (.inr ())) (.inl (.inl (.inr ()))))))))

private theorem def_second_code :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ (∃ a, (pairCode a j i)))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_second_code (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_succ_code {α : Type} (p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ ((nat i) ∧ (succ i j)))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dand (dnat (.inl (.inr ()))) (dsucc (.inl (.inr ())) (.inr ()))))))

private theorem def_succ_code :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ ((nat i) ∧ (succ i j)))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_succ_code (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_compose_code {α : Type} (f g p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ (∃ k, ((app (v f) i k) ∧ (app (v g) k j))))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dex (dand (dapp (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inr ())) (dapp (.inl (.inl (.inl g))) (.inr ()) (.inl (.inr ()))))))))

private theorem def_compose_code (f g : M) :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ (∃ k, ((app f i k) ∧ (app g k j))))))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_compose_code (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![f, g]

private theorem d_pair_code {α : Type} (f g p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ (∃ a, (∃ b, ((app (v f) i a) ∧ ((app (v g) i b) ∧ (pairCode a b j))))))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dapp (.inl (.inl (.inl (.inl f)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl g)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ())))))))))))

private theorem def_pair_code (f g : M) :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ (∃ a, (∃ b, ((app f i a) ∧ ((app g i b) ∧ (pairCode a b j))))))))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_pair_code (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![f, g]

private theorem d_sum_code {α : Type} (p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ (∃ a, (∃ b, ((pairCode a b i) ∧ (add a b j)))))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inr ()))))) (dadd (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ()))))))))))

private theorem def_sum_code :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ (∃ a, (∃ b, ((pairCode a b i) ∧ (add a b j)))))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_sum_code (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_const_code {α : Type} (k p : α) :
    Expressible (M := M) (fun v => (∃ i, (∃ j, ((orderedPair (v p) i j) ∧ ((nat i) ∧ (j = (v k))))))) :=
  (dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dand (dnat (.inl (.inr ()))) (deq (.inr ()) (.inl (.inl k)))))))

private theorem def_const_code (k : M) :
    (Set.univ : Set M).Definable₁ L {p | (∃ i, (∃ j, ((orderedPair p i j) ∧ ((nat i) ∧ (j = k)))))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_const_code (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![k]


/-- An actual graph computed from the oracle u. The relation R is a
    predicate used in the proof to specify that graph. -/
def computes (u : M) (R : M → M → Prop) : Prop :=
  ∃ f, recursiveIn f u ∧ partialGraph f ∧ ∀ i j, app f i j ↔ R i j

theorem partialGraph.typed {f i j : M} (hf : partialGraph f) (ha : app f i j) :
    nat i ∧ nat j := by
  obtain ⟨p, hp, hf'⟩ := ha
  obtain ⟨x, y, hx, hy, hp'⟩ := hf.1 p hf'
  obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hp'
  exact ⟨hx, hy⟩

theorem make_graph (h : M ⊨ zf) (R : M → M → Prop)
    (hd : (Set.univ : Set M).Definable₁ L {p | ∃ i j, orderedPair p i j ∧ R i j})
    (ht : ∀ i j, R i j → nat i ∧ nat j)
    (hu : ∀ i j k, R i j → R i k → j = k) :
    ∃ f, partialGraph f ∧ ∀ i j, app f i j ↔ R i j := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨B, hB⟩ := zf_productBound h w w
  obtain ⟨f, hf⟩ := zf_separation h B hd
  have hf' (i j : M) : app f i j ↔ R i j := by
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨_, u, v, hp', hr⟩ := (hf p).mp hm
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hp'
      exact hr
    · intro hr
      obtain ⟨p, hp⟩ := zf_orderedPair h i j
      obtain ⟨hi, hj⟩ := ht i j hr
      have hmem := hB p i j ((hw.mem_iff _).mpr hi) ((hw.mem_iff _).mpr hj) hp
      exact ⟨p, hp, (hf _).mpr ⟨hmem, i, j, hp, hr⟩⟩
  refine ⟨f, ⟨?_, ?_⟩, hf'⟩
  · intro p hp
    obtain ⟨_, i, j, hpair, hr⟩ := (hf _).mp hp
    exact ⟨i, j, (ht i j hr).1, (ht i j hr).2, hpair⟩
  · exact fun i j k hj hk => hu i j k ((hf' i j).mp hj) ((hf' i k).mp hk)

theorem computes.congr {u : M} {R S : M → M → Prop} (hr : computes u R)
    (he : ∀ i j, R i j ↔ S i j) : computes u S := by
  obtain ⟨f, hf, hp, hg⟩ := hr
  exact ⟨f, hf, hp, fun i j => (hg i j).trans (he i j)⟩

theorem computes.comp (h : M ⊨ zf) {u : M} {R S : M → M → Prop}
    (hr : computes u R) (hs : computes u S) :
    computes u (fun i j => ∃ k, R i k ∧ S k j) := by
  obtain ⟨f, hf, pf, ef⟩ := hr
  obtain ⟨g, hg, pg, eg⟩ := hs
  have ht : ∀ i j, (∃ k, app f i k ∧ app g k j) → nat i ∧ nat j := by
    rintro _ _ ⟨_, ha, hb⟩
    exact ⟨(pf.typed ha).1, (pg.typed hb).2⟩
  have hu : ∀ i j k, (∃ a, app f i a ∧ app g a j) → (∃ b, app f i b ∧ app g b k) → j = k := by
    rintro _ _ _ ⟨a, ha, hj⟩ ⟨b, hb, hk⟩
    have he := pf.2 _ _ _ ha hb
    subst b
    exact pg.2 _ _ _ hj hk
  obtain ⟨k, pk, ek⟩ := make_graph h _ (def_compose_code f g) ht hu
  have hk : combine g f k := Or.inr (Or.inl ⟨pk, fun i j _ _ => ek i j⟩)
  refine ⟨k, hk.recursiveIn pg pf hg hf, pk, fun i j => ?_⟩
  simp only [ek, ef, eg]

theorem computes.pair (h : M ⊨ zf) {u : M} {R S : M → M → Prop}
    (hr : computes u R) (hs : computes u S) :
    computes u (fun i j => ∃ a b, R i a ∧ S i b ∧ pairCode a b j) := by
  obtain ⟨f, hf, pf, ef⟩ := hr
  obtain ⟨g, hg, pg, eg⟩ := hs
  let T := fun i j => ∃ a b, app f i a ∧ app g i b ∧ pairCode a b j
  have ht : ∀ i j, T i j → nat i ∧ nat j := by
    rintro _ _ ⟨_, _, ha, _, hp⟩
    exact ⟨(pf.typed ha).1, hp.2.2.1⟩
  have hu : ∀ i j k, T i j → T i k → j = k := by
    rintro _ _ _ ⟨a, b, ha, hb, hj⟩ ⟨c, d, hc, hd, hk⟩
    have he := pf.2 _ _ _ ha hc
    have he' := pg.2 _ _ _ hb hd
    subst c d
    exact hj.unique h hk
  obtain ⟨k, pk, ek⟩ := make_graph h T (def_pair_code f g) ht hu
  have hk : combine f g k := Or.inl ⟨pk, fun i j _ _ => ek i j⟩
  refine ⟨k, hk.recursiveIn pf pg hf hg, pk, fun i j => ?_⟩
  simp only [ek, T, ef, eg]



theorem first_computed (h : M ⊨ zf) (u : M) :
    computes u (fun p a => ∃ b, pairCode a b p) := by
  let R : M → M → Prop := fun p a => ∃ b, pairCode a b p
  have ht : ∀ i j, R i j → nat i ∧ nat j := by
    rintro _ _ ⟨_, hp⟩
    exact ⟨hp.2.2.1, hp.1⟩
  have hu : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨_, hp⟩ ⟨_, hq⟩
    exact (hp.inj h hq).1
  obtain ⟨f, pf, ef⟩ := make_graph h R def_first_code ht hu
  have hf : basic f := Or.inr (Or.inr (Or.inl ⟨pf, fun i j _ _ => ef i j⟩))
  exact ⟨f, hf.recursiveIn u, pf, ef⟩

theorem second_computed (h : M ⊨ zf) (u : M) :
    computes u (fun p b => ∃ a, pairCode a b p) := by
  let R : M → M → Prop := fun p b => ∃ a, pairCode a b p
  have ht : ∀ i j, R i j → nat i ∧ nat j := by
    rintro _ _ ⟨_, hp⟩
    exact ⟨hp.2.2.1, hp.2.1⟩
  have hu : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨_, hp⟩ ⟨_, hq⟩
    exact (hp.inj h hq).2
  obtain ⟨f, pf, ef⟩ := make_graph h R def_second_code ht hu
  have hf : basic f := Or.inr (Or.inr (Or.inr ⟨pf, fun i j _ _ => ef i j⟩))
  exact ⟨f, hf.recursiveIn u, pf, ef⟩

theorem succ_computed (h : M ⊨ zf) (u : M) :
    computes u (fun i j => nat i ∧ succ i j) := by
  obtain ⟨f, pf, ef⟩ := make_graph h (fun i j => nat i ∧ succ i j) def_succ_code
    (fun _ _ hi => ⟨hi.1, nat.succ h hi.1 hi.2⟩)
    (fun _ _ _ hj hk => zf_succ_unique h hj.2 hk.2)
  have hf : basic f := Or.inr (Or.inl ⟨pf, fun i j hi _ => (ef i j).trans (and_iff_right hi)⟩)
  exact ⟨f, hf.recursiveIn u, pf, ef⟩

theorem id_computed (h : M ⊨ zf) (u : M) :
    computes u (fun i j => nat i ∧ i = j) := by
  apply ((first_computed h u).pair h (second_computed h u)).congr
  intro i j
  constructor
  · rintro ⟨a, b, ⟨_, ha⟩, ⟨_, hb⟩, hp⟩
    have he := (ha.inj h hb).2
    subst b
    exact ⟨ha.2.2.1, ha.unique h hp⟩
  · rintro ⟨hi, rfl⟩
    obtain ⟨a, b, hab⟩ := pairCode_surj h hi
    exact ⟨a, b, ⟨b, hab⟩, ⟨a, hab⟩, hab⟩

/-- On input ⟨a,⟨i,b⟩⟩ the recursion step returns b+1. -/
theorem add_step_computed (h : M ⊨ zf) (u : M) :
    computes u (fun p y => ∃ a k i b, pairCode a k p ∧ pairCode i b k ∧ succ b y) := by
  have hs := second_computed h u
  apply ((hs.comp h hs).comp h (succ_computed h u)).congr
  intro p y
  constructor
  · rintro ⟨b, ⟨k, ⟨a, hk⟩, i, hb⟩, _, hy⟩
    exact ⟨a, k, i, b, hk, hb, hy⟩
  · rintro ⟨a, k, i, b, hk, hb, hy⟩
    exact ⟨b, ⟨k, ⟨a, hk⟩, i, hb⟩, hb.2.1, hy⟩



theorem oracle_computed (h : M ⊨ zf) {u : M} (hu : binary u) : computes u (app u) :=
  ⟨u, recursiveIn.refl u, binary_partialGraph h hu, fun _ _ => Iff.rfl⟩

theorem computes.turingLe (h : M ⊨ zf) {u x : M} (hu : binary u) (hx : binary x)
    (hc : computes u (app x)) : IU822Internal.turingLe x u := by
  obtain ⟨f, hf, pf, ef⟩ := hc
  have px := binary_partialGraph h hx
  have he : f = x := by
    apply zf_extensionality h
    intro p
    constructor
    · intro hp
      obtain ⟨i, j, _, _, hi⟩ := pf.1 p hp
      obtain ⟨q, hq, hqx⟩ := (ef i j).mp ⟨p, hi, hp⟩
      exact zf_orderedPair_unique h hq hi ▸ hqx
    · intro hp
      obtain ⟨i, j, _, _, hi⟩ := px.1 p hp
      obtain ⟨q, hq, hqf⟩ := (ef i j).mpr ⟨p, hi, hp⟩
      exact zf_orderedPair_unique h hq hi ▸ hqf
  subst f
  exact ⟨hx, hu, hf⟩

private theorem d_const_computed {α : Type} (u k : α) :
    Expressible (M := M) (fun v => (∃ f, ((recursiveIn f (v u)) ∧ ((partialGraph f) ∧ (∀ i, (∀ j, ((app f i j) ↔ ((nat i) ∧ (j = (v k)))))))))) :=
  (dex (dand (drecursiveIn (.inr ()) (.inl u)) (dand (dpartialGraph (.inr ())) (dall (dall (Code.diff (dapp (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dand (dnat (.inl (.inr ()))) (deq (.inr ()) (.inl (.inl (.inl k)))))))))))

private theorem def_const_computed (u : M) :
    (Set.univ : Set M).Definable₁ L {k | (∃ f, ((recursiveIn f u) ∧ ((partialGraph f) ∧ (∀ i, (∀ j, ((app f i j) ↔ ((nat i) ∧ (j = k))))))))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_const_computed (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![u]


theorem const_computed (h : M ⊨ zf) (u : M) {k : M} (hk : nat k) :
    computes u (fun i j => nat i ∧ j = k) := by
  refine zf_induction h (def_const_computed u) ?_ ?_ k hk
  · intro z hz
    obtain ⟨f, pf, ef⟩ := make_graph h (fun i j => nat i ∧ j = z) (def_const_code z)
      (fun _ _ hj => ⟨hj.1, hj.2.symm ▸ zero.nat h hz⟩)
      (fun _ _ _ hj hl => hj.2.trans hl.2.symm)
    have hf : basic f := Or.inl ⟨pf, fun i j hi _ => (ef i j).trans
      ⟨fun hb => hb.2.symm ▸ hz, fun hb => ⟨hi, zf_zero_unique h hb hz⟩⟩⟩
    exact ⟨f, hf.recursiveIn u, pf, ef⟩
  · intro z w hn ih hs
    change computes u (fun i j => nat i ∧ j = z) at ih
    change computes u (fun i j => nat i ∧ j = w)
    apply (ih.comp h (succ_computed h u)).congr
    intro i j
    constructor
    · rintro ⟨l, ⟨hi, rfl⟩, _, hl⟩
      exact ⟨hi, zf_succ_unique h hl hs⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨z, ⟨hi, rfl⟩, hn, hs⟩



private theorem sum_trace (h : M ⊨ zf) {f g : M}
    (ef : ∀ i j, app f i j ↔ nat i ∧ i = j)
    (eg : ∀ p y, app g p y ↔ ∃ a k i b, pairCode a k p ∧ pairCode i b k ∧ succ b y)
    (p y : M) :
    (∃ a n, pairCode a n p ∧ add a n y) ↔ precRun f g p y := by
  constructor
  · rintro ⟨a, n, hp, w, len, z, t, hw, _, _, _, hl, hz, ht, ha, hy, hs⟩
    refine ⟨a, n, z, w, len, t, a, hp, hz, hw, hl, ht,
      (ef _ _).mpr ⟨hp.1, rfl⟩, ha, hy, ?_⟩
    intro i hi
    obtain ⟨j, u, v, hij, hu, hv, huv⟩ := hs i hi
    have hni : nat i := nat.mem_nat h hp.2.1 i hi
    have hnu := (hw.mem_iff _).mp (app_typed ht hu).2
    obtain ⟨k, hk⟩ := pairCode_total h hni hnu
    obtain ⟨l, hkl⟩ := pairCode_total h hp.1 hk.2.2.1
    exact ⟨j, u, v, k, l, hij, hu, hv, hk, hkl, (eg _ _).mpr ⟨a, k, i, u, hkl, hk, huv⟩⟩
  · rintro ⟨a, n, z, w, len, t, b, hp, hz, hw, hl, ht, hb, ha, hy, hs⟩
    have hab := ((ef _ _).mp hb).2
    subst b
    refine ⟨a, n, hp, w, len, z, t, hw, (hw.mem_iff _).mpr hp.1,
      (hw.mem_iff _).mpr hp.2.1, (app_typed ht hy).2, hl, hz, ht, ha, hy, ?_⟩
    intro i hi
    obtain ⟨j, u, v, k, l, hij, hu, hv, hk, hlk, hg⟩ := hs i hi
    obtain ⟨a', k', i', u', hl', hk', hs'⟩ := (eg _ _).mp hg
    obtain ⟨rfl, rfl⟩ := hlk.inj h hl'
    obtain ⟨rfl, rfl⟩ := hk.inj h hk'
    exact ⟨j, u, v, hij, hu, hv, hs'⟩

theorem sum_computed (h : M ⊨ zf) (u : M) :
    computes u (fun p y => ∃ a n, pairCode a n p ∧ add a n y) := by
  let R : M → M → Prop := fun p y => ∃ a n, pairCode a n p ∧ add a n y
  have ht : ∀ i j, R i j → nat i ∧ nat j := by
    rintro _ _ ⟨_, _, hp, ha⟩
    exact ⟨hp.2.2.1, ha.nat.2.2⟩
  have hu : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨a, n, hp, ha⟩ ⟨b, m, hq, hb⟩
    obtain ⟨rfl, rfl⟩ := hp.inj h hq
    exact zf_add_unique h ha hb
  obtain ⟨k, pk, ek⟩ := make_graph h R def_sum_code ht hu
  obtain ⟨f, hf, pf, ef⟩ := id_computed h u
  obtain ⟨g, hg, pg, eg⟩ := add_step_computed h u
  have hk : combine f g k := Or.inr (Or.inr ⟨pk,
    fun i j _ _ => (ek i j).trans (sum_trace h ef eg i j)⟩)
  exact ⟨k, hk.recursiveIn pf pg hf hg, pk, ek⟩

theorem double_computed (h : M ⊨ zf) (u : M) :
    computes u (fun i j => add i i j) := by
  have hi := id_computed h u
  apply ((hi.pair h hi).comp h (sum_computed h u)).congr
  intro i j
  constructor
  · rintro ⟨k, ⟨a, b, ⟨_, rfl⟩, ⟨_, rfl⟩, hp⟩, x, y, hq, ha⟩
    obtain ⟨rfl, rfl⟩ := hp.inj h hq
    exact ha
  · intro ha
    obtain ⟨k, hp⟩ := pairCode_total h ha.nat.1 ha.nat.1
    exact ⟨k, ⟨i, i, ⟨ha.nat.1, rfl⟩, ⟨ha.nat.1, rfl⟩, hp⟩, i, i, hp, ha⟩

theorem odd_computed (h : M ⊨ zf) (u : M) :
    computes u (fun i j => ∃ e, add i i e ∧ succ e j) := by
  apply ((double_computed h u).comp h (succ_computed h u)).congr
  intro i j
  exact ⟨fun ⟨e, he, _, hs⟩ => ⟨e, he, hs⟩, fun ⟨e, he, hs⟩ => ⟨e, he, he.nat.2.2, hs⟩⟩

theorem column_computed (h : M ⊨ zf) (u : M) {k : M} (hk : nat k) :
    computes u (fun i j => pairCode k i j) := by
  apply ((const_computed h u hk).pair h (id_computed h u)).congr
  intro i j
  constructor
  · rintro ⟨a, b, ⟨_, rfl⟩, ⟨_, rfl⟩, hp⟩
    exact hp
  · intro hp
    exact ⟨k, i, ⟨hp.2.1, rfl⟩, ⟨hp.2.1, rfl⟩, hp⟩



/-- A column is read at its own internal natural number, including all
    nonstandard indices in a nonstandard model. -/
def column (u k x : M) : Prop :=
  binary u ∧ nat k ∧ binary x ∧
    ∀ i j, pairCode k i j → ∀ b, app u j b ↔ app x i b

theorem column.turingLe (h : M ⊨ zf) {u k x : M} (hc : column u k x) :
    IU822Internal.turingLe x u := by
  obtain ⟨hu, hk, hx, he⟩ := hc
  refine computes.turingLe h hu hx ?_
  apply ((column_computed h u hk).comp h (oracle_computed h hu)).congr
  intro i b
  constructor
  · rintro ⟨j, hp, hj⟩
    exact (he i j hp b).mp hj
  · intro hi
    have hn := ((binary_partialGraph h hx).typed hi).1
    obtain ⟨j, hp⟩ := pairCode_total h hk hn
    exact ⟨j, hp, (he i j hp b).mpr hi⟩

end Oracle
open Oracle

theorem interleave.left (h : M ⊨ zf) {j c r : M} (hj : interleave j c r) :
    turingLe c j := by
  refine computes.turingLe h hj.1 hj.2.1 ?_
  apply ((double_computed h j).comp h (oracle_computed h hj.1)).congr
  intro i b
  constructor
  · rintro ⟨e, he, ha⟩
    exact (even_read h he c r b).mp ((hj.read h he.nat.2.2 b).mp ha)
  · intro hc
    have hi := ((binary_partialGraph h hj.2.1).typed hc).1
    obtain ⟨e, _, he, _, hr⟩ := hj.2.2.2 i hi
    exact ⟨e, he, (hr b).1.mpr hc⟩

theorem interleave.right (h : M ⊨ zf) {j c r : M} (hj : interleave j c r) :
    turingLe r j := by
  refine computes.turingLe h hj.1 hj.2.2.1 ?_
  apply ((odd_computed h j).comp h (oracle_computed h hj.1)).congr
  intro i b
  constructor
  · rintro ⟨o, ⟨e, he, hs⟩, ha⟩
    exact (odd_read h he hs c r b).mp ((hj.read h (nat.succ h he.nat.2.2 hs) b).mp ha)
  · intro hr
    have hi := ((binary_partialGraph h hj.2.2.1).typed hr).1
    obtain ⟨e, o, he, ho, hv⟩ := hj.2.2.2 i hi
    exact ⟨o, ⟨e, he, ho⟩, (hv b).2.mpr hr⟩

theorem aboveJoin.components (h : M ⊨ zf) {d c r : M} (hd : aboveJoin d c r) :
    above d c ∧ above d r := by
  obtain ⟨j, hj, ha⟩ := hd
  exact ⟨ha.downward (hj.left h), ha.downward (hj.right h)⟩

end IU822Internal

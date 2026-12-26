import IU822Borel
import IU822Bank
import IU822State
import IU822Piece

/-!
Maximal closed-piece selection for the measure half of Lemma 8.2.2.

For each internal rational threshold attainable by a closed piece with
a winning-record oracle, choose one such piece via its prefix code. A
positive piece missed by their union would allow the numerator to be
incremented without bound at a fixed denominator. This contradiction is
an induction in the model, including for nonstandard denominators.
-/

namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding JoinProof Oracle
universe u
variable {M : Type u} [L.Structure M]

namespace Maximal

def leN (a b : M) : Prop := mem a b ∨ a = b

theorem dleN {α : Type} (a b : α) :
    Expressible (M := M) (fun v => leN (v a) (v b)) :=
  dor (dmem a b) (deq a b)

private theorem d_le_step {α : Type} (j : α) :
    Expressible (M := M) (fun v => (∀ a, (∀ b, ((mem a (v j)) → ((succ a b) → (leN b (v j))))))) :=
  (dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl j))) (dimp (dsucc (.inl (.inr ())) (.inr ())) (dleN (.inr ()) (.inl (.inl j)))))))

private theorem def_le_step :
    (Set.univ : Set M).Definable₁ L {j | (∀ a, (∀ b, ((mem a j) → ((succ a b) → (leN b j)))))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_le_step (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0

private theorem d_zero_le {α : Type} (z j : α) :
    Expressible (M := M) (fun v => (leN (v z) (v j))) :=
  (dleN z j)

private theorem def_zero_le (z : M) :
    (Set.univ : Set M).Definable₁ L {j | (leN z j)} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_zero_le (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![z]

private theorem d_compare {α : Type} (a j : α) :
    Expressible (M := M) (fun v => ((leN (v a) (v j)) ∨ (mem (v j) (v a)))) :=
  (dor (dleN a j) (dmem j a))

private theorem def_compare (a : M) :
    (Set.univ : Set M).Definable₁ L {j | ((leN a j) ∨ (mem j a))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_compare (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![a]

private theorem d_add_zero {α : Type} (z i : α) :
    Expressible (M := M) (fun v => (add (v z) (v i) (v i))) :=
  (dadd z i i)

private theorem def_add_zero (z : M) :
    (Set.univ : Set M).Definable₁ L {i | (add z i i)} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_add_zero (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![z]

private theorem d_mul_zero {α : Type} (z i : α) :
    Expressible (M := M) (fun v => (mul (v z) (v i) (v z))) :=
  (dmul z i z)

private theorem def_mul_zero (z : M) :
    (Set.univ : Set M).Definable₁ L {i | (mul z i z)} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_mul_zero (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![z]

private theorem d_sum_lower {α : Type} (a i : α) :
    Expressible (M := M) (fun v => (∀ x, ((add (v a) (v i) x) → (leN (v a) x)))) :=
  (dall (dimp (dadd (.inl a) (.inl i) (.inr ())) (dleN (.inl a) (.inr ()))))

private theorem def_sum_lower (a : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, ((add a i x) → (leN a x)))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_sum_lower (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![a]

private theorem d_sum_mono {α : Type} (a b i : α) :
    Expressible (M := M) (fun v => (∀ x, (∀ y, ((add (v a) (v i) x) → ((add (v b) (v i) y) → (leN x y)))))) :=
  (dall (dall (dimp (dadd (.inl (.inl a)) (.inl (.inl i)) (.inl (.inr ()))) (dimp (dadd (.inl (.inl b)) (.inl (.inl i)) (.inr ())) (dleN (.inl (.inr ())) (.inr ()))))))

private theorem def_sum_mono (a b : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, (∀ y, ((add a i x) → ((add b i y) → (leN x y)))))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_sum_mono (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![a, b]

private theorem d_mul_step {α : Type} (a b i : α) :
    Expressible (M := M) (fun v => (∀ x, (∀ y, ((mul (v a) (v i) x) → ((mul (v b) (v i) y) → (((zero (v i)) ∧ (x = y)) ∨ (mem x y))))))) :=
  (dall (dall (dimp (dmul (.inl (.inl a)) (.inl (.inl i)) (.inl (.inr ()))) (dimp (dmul (.inl (.inl b)) (.inl (.inl i)) (.inr ())) (dor (dand (dzero (.inl (.inl i))) (deq (.inl (.inr ())) (.inr ()))) (dmem (.inl (.inr ())) (.inr ())))))))

private theorem def_mul_step (a b : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, (∀ y, ((mul a i x) → ((mul b i y) → (((zero i) ∧ (x = y)) ∨ (mem x y))))))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_mul_step (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![a, b]

private theorem d_mul_lower {α : Type} (c i : α) :
    Expressible (M := M) (fun v => (∀ x, ((mul (v c) (v i) x) → (leN (v i) x)))) :=
  (dall (dimp (dmul (.inl c) (.inl i) (.inr ())) (dleN (.inl i) (.inr ()))))

private theorem def_mul_lower (c : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ x, ((mul c i x) → (leN i x)))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_mul_lower (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![c]


theorem le_step (h : M ⊨ zf) {a b j : M} (hj : nat j)
    (ha : mem a j) (hs : succ a b) : leN b j := by
  refine zf_induction h def_le_step ?_ ?_ j hj a b ha hs
  · exact fun _ hz x _ hm => (hz x hm).elim
  · intro x y _ ih hxy c d hm hd
    rcases (hxy _).mp hm with hcx | heq
    · exact Or.inl ((hxy _).mpr (ih c d hcx hd))
    · subst c
      exact Or.inr (zf_succ_unique h hd hxy)

theorem zero_le (h : M ⊨ zf) {z i : M} (hz : zero z) (hi : nat i) : leN z i := by
  refine zf_induction h (def_zero_le z) ?_ ?_ i hi
  · exact fun _ he => Or.inr (zf_zero_unique h hz he)
  · exact fun _ _ _ ih hs => Or.inl ((hs _).mpr ih)

theorem comparable (h : M ⊨ zf) {a i : M} (ha : nat a) (hi : nat i) :
    leN a i ∨ mem i a := by
  refine zf_induction h (def_compare a) ?_ ?_ i hi
  · intro e he
    exact (zero_le h he ha).elim Or.inr (fun eq => Or.inl (Or.inr eq.symm))
  · intro x y _ ih hs
    rcases ih with hx | hx
    · exact Or.inl (Or.inl ((hs _).mpr hx))
    · exact (le_step h ha hx hs).elim Or.inr (fun eq => Or.inl (Or.inr eq.symm))

theorem leN.subset (h : M ⊨ zf) {a i : M} (hi : nat i) (hle : leN a i) : sub a i := by
  rcases hle with hm | rfl
  · exact fun x hx => nat.transitive h hi _ _ hm hx
  · exact fun _ hx => hx

theorem zero_add (h : M ⊨ zf) {z i : M} (hz : zero z) (hi : nat i) : add z i i := by
  refine zf_induction h (def_add_zero z) ?_ ?_ i hi
  · intro e he
    have eq := zf_zero_unique h hz he
    subst e
    exact zf_add_zero h (zero.nat h hz) hz
  · exact fun _ _ _ ih hs => zf_add_succ h ih hs hs

theorem zero_mul (h : M ⊨ zf) {z i : M} (hz : zero z) (hi : nat i) : mul z i z := by
  refine zf_induction h (def_mul_zero z) ?_ ?_ i hi
  · intro e he
    have eq := zf_zero_unique h hz he
    subst e
    exact zf_mul_zero h (zero.nat h hz) hz
  · exact fun _ _ _ ih hs => zf_mul_succ h ih hs (zf_add_zero h (zero.nat h hz) hz)



theorem sum_lower (h : M ⊨ zf) {a i x : M} (hx : add a i x) : leN a x := by
  have ha := hx.nat.1
  refine zf_induction h (def_sum_lower a) ?_ ?_ i hx.nat.2.1 x hx
  · exact fun _ hz _ he => Or.inr (zf_add_unique h (zf_add_zero h ha hz) he)
  · intro j k hj ih hs y hy
    obtain ⟨u, hu⟩ := zf_add h ha hj
    obtain ⟨v, hv⟩ := zf_succ h u
    have eq := zf_add_unique h hy (zf_add_succ h hu hs hv)
    subst y
    exact Or.inl ((hv a).mpr (ih u hu))

theorem sum_strict (h : M ⊨ zf) {a i x : M} (hx : add a i x) (hi : ¬zero i) :
    mem a x := by
  rcases zf_pred h hx.nat.2.1 with he | ⟨j, hj, hs⟩
  · exact (hi he).elim
  obtain ⟨u, hu⟩ := zf_add h hx.nat.1 hj
  obtain ⟨v, hv⟩ := zf_succ h u
  rw [zf_add_unique h hx (zf_add_succ h hu hs hv)]
  exact (hv a).mpr (sum_lower h hu)

theorem sum_mono (h : M ⊨ zf) {a b i x y : M} (hab : leN a b)
    (hx : add a i x) (hy : add b i y) : leN x y := by
  have ha := hx.nat.1
  have hb := hy.nat.1
  refine zf_induction h (def_sum_mono a b) ?_ ?_ i hx.nat.2.1 x y hx hy
  · intro e he l r hl hr
    rw [zf_add_unique h hl (zf_add_zero h ha he), zf_add_unique h hr (zf_add_zero h hb he)]
    exact hab
  · intro j k hj ih hs l r hl hr
    obtain ⟨t, ht⟩ := zf_add h ha hj
    obtain ⟨s, hu⟩ := zf_add h hb hj
    obtain ⟨p, hp⟩ := zf_succ h t
    obtain ⟨q, hq⟩ := zf_succ h s
    rw [zf_add_unique h hl (zf_add_succ h ht hs hp),
      zf_add_unique h hr (zf_add_succ h hu hs hq)]
    exact le_step h (nat.succ h hu.nat.2.2 hq) ((hq t).mpr (ih t s ht hu)) hp

theorem mul_strict (h : M ⊨ zf) {a b i x y : M} (hab : succ a b)
    (hx : mul a i x) (hy : mul b i y) (hi : ¬zero i) : mem x y := by
  have ha := hx.nat.1
  have hb := hy.nat.1
  have claim : zero i ∧ x = y ∨ mem x y := by
    refine zf_induction h (def_mul_step a b) ?_ ?_ i hx.nat.2.1 x y hx hy
    · intro e he l r hl hr
      rw [zf_mul_unique h hl (zf_mul_zero h ha he), zf_mul_unique h hr (zf_mul_zero h hb he)]
      exact Or.inl ⟨he, rfl⟩
    · intro j k hj ih hs l r hl hr
      obtain ⟨t, ht⟩ := zf_mul h ha hj
      obtain ⟨s, hu⟩ := zf_mul h hb hj
      obtain ⟨p, hp⟩ := zf_add h ht.nat.2.2 ha
      obtain ⟨q, hq⟩ := zf_add h hu.nat.2.2 ha
      obtain ⟨v, hv⟩ := zf_succ h q
      rw [zf_mul_unique h hl (zf_mul_succ h ht hs hp),
        zf_mul_unique h hr (zf_mul_succ h hu hs (zf_add_succ h hq hab hv))]
      have hts : leN t s := (ih t s ht hu).elim (fun he => Or.inr he.2) Or.inl
      exact Or.inr ((hv p).mpr (sum_mono h hts hp hq))
  exact claim.elim (fun e => (hi e.1).elim) id

theorem mul_lower (h : M ⊨ zf) {c i x : M} (hc : ¬zero c) (hx : mul c i x) :
    leN i x := by
  have hn := hx.nat.1
  refine zf_induction h (def_mul_lower c) ?_ ?_ i hx.nat.2.1 x hx
  · exact fun _ he _ hu => Or.inr (zf_mul_unique h (zf_mul_zero h hn he) hu)
  · intro j k hj ih hs y hy
    obtain ⟨t, ht⟩ := zf_mul h hn hj
    obtain ⟨s, hu⟩ := zf_add h ht.nat.2.2 hn
    rw [zf_mul_unique h hy (zf_mul_succ h ht hs hu)]
    have hts := sum_strict h hu hc
    have hjs : mem j s := (ih t ht).elim
      (fun hm => nat.transitive h hu.nat.2.2 _ _ hts hm) (fun he => he.symm ▸ hts)
    exact le_step h hu.nat.2.2 hjs hs

theorem app_fraction {v a b : M} (hv : unitCut v) (ha : app v a b) :
    fraction a b ∧ mem a b := by
  obtain ⟨p, hp, hm⟩ := ha
  obtain ⟨x, y, hq, hf, hxy⟩ := hv.1 p hm
  obtain ⟨rfl, rfl⟩ := IU822Internal.orderedPair_inj hp hq
  exact ⟨hf, hxy⟩

/-- Every positive cut admits a lower bound with any prescribed numerator. -/
theorem positive_scale (h : M ⊨ zf) {v : M} (hv : unitCut v) (hp : ¬zero v)
    {n : M} (hn : nat n) : ∃ e, fraction n e ∧ app v n e := by
  have hex : ∃ p, mem p v := Classical.byContradiction
    (fun hn => hp (fun p hm => hn ⟨p, hm⟩))
  obtain ⟨p, hm⟩ := hex
  obtain ⟨a, b, hab, hf, _⟩ := hv.1 p hm
  obtain ⟨c, d, hcd, hc, _, _, _, hym, hxy⟩ := (hv.2 a b hf).mp ⟨p, hab, hm⟩
  have hnc : ¬zero c := by
    intro hzero
    have he := zf_mul_unique h hym (zero_mul h hzero hf.2.1)
    exact hzero _ (he ▸ hxy)
  obtain ⟨x, hx⟩ := zf_mul h hn hcd.2.1
  obtain ⟨e, he⟩ := zf_succ h x
  have hne := nat.succ h hx.nat.2.2 he
  obtain ⟨y, hy⟩ := zf_mul h hcd.1 hne
  have hxy' := (mul_lower h hnc hy).subset h hy.nat.2.2 x he.self
  have hfe : fraction n e := ⟨hn, hne, fun hz => hz x he.self⟩
  exact ⟨e, hfe, (hv.2 _ _ hfe).mpr ⟨c, d, hcd, hc, x, y, hx, hy, hxy'⟩⟩



theorem sum_mono_left (h : M ⊨ zf) {x y s : M} (hx : unitCut x) (hs : sumCut x y s) :
    ∀ a b, app x a b → app s a b := by
  intro a b ha
  have hf := (app_fraction hx ha).1
  obtain ⟨p, e, hp, hpe, hlt⟩ := (hx.2 _ _ hf).mp ha
  obtain ⟨z, hz⟩ := zf_empty h
  exact (hs _ _ hf).mpr ⟨p, z, e, p, hp, ⟨zero.nat h hz, hp.2⟩,
    Or.inr hpe, Or.inl hz, zf_add_zero h hp.1 hz, hlt⟩

theorem sum_mono_right (h : M ⊨ zf) {x y s : M} (hy : unitCut y) (hs : sumCut x y s) :
    ∀ a b, app y a b → app s a b := by
  intro a b ha
  have hf := (app_fraction hy ha).1
  obtain ⟨p, e, hp, hpe, hlt⟩ := (hy.2 _ _ hf).mp ha
  obtain ⟨z, hz⟩ := zf_empty h
  exact (hs _ _ hf).mpr ⟨z, p, e, p, ⟨zero.nat h hz, hp.2⟩, hp,
    Or.inl hz, Or.inr hpe, zero_add h hz hp.1, hlt⟩

theorem cut_sub (h : M ⊨ zf) {v w : M} (hv : unitCut v)
    (hle : ∀ a b, app v a b → app w a b) : sub v w := by
  intro p hp
  obtain ⟨a, b, hab, _⟩ := hv.1 p hp
  obtain ⟨q, hq, hw⟩ := hle a b ⟨p, hab, hp⟩
  exact zf_orderedPair_unique h hq hab ▸ hw

theorem sum_zero (h : M ⊨ zf) {x z s : M} (hx : unitCut x) (hz : zero z) (hu : unitCut s)
    (hs : sumCut x z s ∨ sumCut z x s) : s = x := by
  have le : sub x s := cut_sub h hx
    (hs.elim (sum_mono_left h hx) (sum_mono_right h hx))
  have ge : sub s x := by
    apply cut_sub h hu
    intro a b ha
    have hf := (app_fraction hu ha).1
    have key : ∀ u e, fraction u e → (zero u ∨ app x u e) → ratioLT a b u e → app x a b := by
      intro u e he he' hlt
      rcases he' with hzero | he'
      · obtain ⟨v, w, _, hw, hvw⟩ := hlt
        have eq := zf_mul_unique h hw (zero_mul h hzero hf.2.1)
        exact (hzero _ (eq ▸ hvw)).elim
      · exact (hx.2 _ _ hf).mpr ⟨u, e, he, he', hlt⟩
    have hz' : ∀ c e, (zero c ∨ app z c e) → zero c := by
      rintro c e (ho | ⟨p, _, hp⟩)
      · exact ho
      · exact (hz p hp).elim
    rcases hs with hs | hs
    · obtain ⟨u, v, e, t, he, _, hx', h0, ht, hlt⟩ := (hs _ _ hf).mp ha
      have eq := zf_add_unique h ht (zf_add_zero h he.1 (hz' _ _ h0))
      subst t
      exact key _ _ he hx' hlt
    · obtain ⟨u, v, e, t, _, he, h0, hx', ht, hlt⟩ := (hs _ _ hf).mp ha
      have eq := zf_add_unique h ht (zero_add h (hz' _ _ h0) he.1)
      subst t
      exact key _ _ he hx' hlt
  exact zf_extensionality h s x (fun p => ⟨ge p, le p⟩)

def pad (z o X Y i B : M) : Prop :=
  (i = z ∧ B = X) ∨ (i = o ∧ B = Y) ∨ (i ≠ z ∧ i ≠ o ∧ B = z)

theorem dpad {α : Type} (z o X Y i B : α) :
    Expressible (M := M) (fun v => pad (v z) (v o) (v X) (v Y) (v i) (v B)) :=
  dor (dand (deq i z) (deq B X)) (dor (dand (deq i o) (deq B Y))
    (dand (dnot (deq i z)) (dand (dnot (deq i o)) (deq B z))))

theorem dpadGraph {α : Type} (z o X Y i p : α) :
    Expressible (M := M) (fun v => ∃ B, orderedPair (v p) (v i) B ∧
      pad (v z) (v o) (v X) (v Y) (v i) B) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ()))
    (dpad (.inl z) (.inl o) (.inl X) (.inl Y) (.inl i) (.inr ())))

omit [L.Structure M] in
theorem pad_unique {z o : M} (hne : z ≠ o) (X Y i : M) : ∃! B, pad z o X Y i B := by
  by_cases hi : i = z
  · subst i
    refine ⟨X, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro B (hB | hB | hB)
    · exact hB.2
    · exact (hne hB.1).elim
    · exact (hB.1 rfl).elim
  by_cases hj : i = o
  · subst i
    refine ⟨Y, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro B (hB | hB | hB)
    · exact (hi hB.1).elim
    · exact hB.2
    · exact (hB.2.1 rfl).elim
  refine ⟨z, Or.inr (Or.inr ⟨hi, hj, rfl⟩), ?_⟩
  rintro B (hB | hB | hB)
  · exact (hi hB.1).elim
  · exact (hj hB.1).elim
  · exact hB.2.2

theorem pad_sequence (h : M ⊨ zf) {z o X Y : M} (hz : zero z) (ho : succ z o)
    (hX : borel X) (hY : borel Y) :
    ∃ F D, sequenceIn F D ∧ (∀ i B, nat i → app F i B → borel B) ∧
      (∀ i B, nat i → (app F i B ↔ pad z o X Y i B)) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨D, hD, _⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L
      {p | ∃ B, orderedPair p.2 p.1 B ∧ pad z o X Y p.1 B} :=
    parameters (M := M) (n := 4) (k := 2)
      (dpadGraph (α := Fin 4 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0) (.inr 1))
      ![z, o, X, Y]
  have hne : z ≠ o := fun he => zf_no_mem_self h o (he ▸ ho.self)
  have hb : ∀ i B, mem i w → pad z o X Y i B → mem B D := by
    rintro i B _ (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩)
    · exact (hD.2 _).mpr hX
    · exact (hD.2 _).mpr hY
    · exact (hD.2 _).mpr (zf_borel_empty h hz)
  obtain ⟨F, hg, he⟩ := CodeChoice.replaceGraph h w D (pad z o X Y) hd
    (fun i _ => pad_unique hne X Y i) hb
  exact ⟨F, D, ⟨w, hw, hg⟩,
    fun _ _ _ ha => (hD.2 _).mp (app_typed hg ha).2,
    fun i B hi => he i B ((hw.mem_iff _).mpr hi)⟩



theorem pad_disjoint {F z o X Y : M} (hz : zero z)
    (hp : ∀ i B, nat i → (app F i B ↔ pad z o X Y i B))
    (hd : ∀ r, mem r X → ¬mem r Y) : disjointSequence F := by
  intro i j hi hj hne A B ha hb r hra hrb
  rcases (hp i A hi).mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
  · rcases (hp j B hj).mp hb with ⟨he, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact hne he.symm
    · exact hd r hra hrb
    · exact hz r hrb
  · rcases (hp j B hj).mp hb with ⟨_, rfl⟩ | ⟨he, _⟩ | ⟨_, _, rfl⟩
    · exact hd r hrb hra
    · exact hne he.symm
    · exact hz r hrb
  · exact hz r hra

theorem pad_union (h : M ⊨ zf) {F z o X Y U : M} (hz : zero z) (ho : succ z o)
    (hp : ∀ i B, nat i → (app F i B ↔ pad z o X Y i B)) (hu : unionOf F U) :
    ∀ r, mem r U ↔ mem r X ∨ mem r Y := by
  intro r
  have hn := zero.nat h hz
  have hm := nat.succ h hn ho
  refine (hu r).trans ⟨?_, ?_⟩
  · rintro ⟨i, B, hi, ha, hr⟩
    rcases (hp i B hi).mp ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl hr
    · exact Or.inr hr
    · exact (hz r hr).elim
  · rintro (hr | hr)
    · exact ⟨z, X, hn, (hp _ _ hn).mpr (Or.inl ⟨rfl, rfl⟩), hr⟩
    · exact ⟨o, Y, hm, (hp _ _ hm).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hr⟩

private theorem d_psumBound {α : Type} (S q i : α) :
    Expressible (M := M) (fun v => (∀ p, ((app (v S) (v i) p) → (sub p (v q))))) :=
  (dall (dimp (dapp (.inl S) (.inl i) (.inr ())) (dsub (.inr ()) (.inl q))))

private theorem def_psumBound (S q : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ p, ((app S i p) → (sub p q)))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_psumBound (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![S, q]


theorem measure_unique {μ X x y : M} (hm : borelProbability μ)
    (hx : app μ X x) (hy : app μ X y) : x = y := by
  obtain ⟨_, _, _, hg, _⟩ := hm
  exact app_unique hg hx hy

theorem cut_of_value {μ X x : M} (hm : borelProbability μ)
    (hx : app μ X x) : unitCut x := by
  obtain ⟨_, _, _, hg, hc, _⟩ := hm
  exact hc X x (app_typed hg hx).1 hx

theorem borel_of_value {μ X x : M} (hm : borelProbability μ)
    (hx : app μ X x) : borel X := by
  obtain ⟨_, _, hd, hg, _⟩ := hm
  exact (hd.2 X).mp (app_typed hg hx).1

theorem partial_step {μ S F D i j X x p : M} (hm : borelProbability μ)
    (hf : sequenceIn F D) (hs : partialSums μ F S) (hi : nat i)
    (hj : succ i j) (hX : app F i X) (hx : app μ X x) (hp : app S i p) :
    ∃ q, app S j q ∧ sumCut p x q := by
  obtain ⟨_, _, hg⟩ := hf
  obtain ⟨_, _, _, hsg⟩ := hs.1
  obtain ⟨Y, y, u, q, hY, hy, hu, hq, hsum⟩ := hs.2.2.2 i j hi hj
  have he := app_unique hg hX hY
  subst Y
  have he' := measure_unique hm hx hy
  have he'' := app_unique hsg hp hu
  subst y u
  exact ⟨q, hq, hsum⟩

theorem two_term (h : M ⊨ zf) {μ X Y x y : M} (hm : borelProbability μ)
    (hx : app μ X x) (hy : app μ Y y) (hd : ∀ r, mem r X → ¬mem r Y) :
    ∃ U v, borel U ∧ (∀ r, mem r U ↔ mem r X ∨ mem r Y) ∧ app μ U v ∧ sumCut x y v := by
  have norm : normalized μ := by
    obtain ⟨_, _, _, _, _, hnorm, _⟩ := hm
    exact hnorm
  obtain ⟨_, _, z, o, _, _, hz, ho, _, hzero⟩ := norm
  have hnz := zero.nat h hz
  have hno := nat.succ h hnz ho
  obtain ⟨t, ht⟩ := zf_succ h o
  have hnt := nat.succ h hno ht
  obtain ⟨F, D, hf, hb, hp⟩ := pad_sequence h hz ho (borel_of_value hm hx) (borel_of_value hm hy)
  obtain ⟨U, v, S, hU, hu, hv, hcut, hs, hsup⟩ :=
    hm.series hf hb (pad_disjoint hz hp hd)
  obtain ⟨_, _, _, hg⟩ := hs.1
  obtain ⟨e, he, hS⟩ := hs.2.2.1
  have heq := zf_zero_unique h he hz
  subst e
  have hFz := (hp z X hnz).mpr (Or.inl ⟨rfl, rfl⟩)
  have hFo := (hp o Y hno).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨l, hl, hsl⟩ := partial_step hm hf hs hnz ho hFz hx hS
  have hlx := sum_zero h (cut_of_value hm hx) hz (hs.2.1 o l hno hl) (Or.inr hsl)
  subst l
  obtain ⟨q, hq, hsum⟩ := partial_step hm hf hs hno ht hFo hy hl
  have hqcut := hs.2.1 t q hnt hq
  have hxq := cut_sub h (cut_of_value hm hx) (sum_mono_left h (cut_of_value hm hx) hsum)
  have hbound : ∀ i, nat i → ∀ p, app S i p → sub p q := by
    refine zf_induction h (def_psumBound S q) ?_ ?_
    · intro i hi p hsp
      have ei := zf_zero_unique h hi hz
      subst i
      rw [app_unique hg hsp hS]
      exact fun r hr => (hz r hr).elim
    · intro i j hi ih hij p hsp
      by_cases hiz : i = z
      · subst i
        have ejo := zf_succ_unique h hij ho
        subst j
        rw [app_unique hg hsp hl]
        exact hxq
      by_cases hio : i = o
      · subst i
        have ejt := zf_succ_unique h hij ht
        subst j
        rw [app_unique hg hsp hq]
        exact fun _ hm' => hm'
      have hfz := (hp i z hi).mpr (Or.inr (Or.inr ⟨hiz, hio, rfl⟩))
      obtain ⟨X', y', p', q', hfx, hval, hsi, hsj, hsum'⟩ := hs.2.2.2 i j hi hij
      have heX := (pad_unique (z := z) (o := o) (fun he => zf_no_mem_self h o (he ▸ ho.self)) X Y i).unique
        ((hp i X' hi).mp hfx) ((hp i z hi).mp hfz)
      subst X'
      have hyz := measure_unique hm hval hzero
      have heq' := app_unique hg hsj hsp
      subst y' q'
      have hsame := sum_zero h (hs.2.1 i p' hi hsi) hz
        (hs.2.1 j p (nat.succ h hi hij) hsp) (Or.inl hsum')
      rw [hsame]
      exact ih p' hsi
  have hvq : sub v q := by
    intro p hmem
    obtain ⟨a, b, hab, hf', _⟩ := hcut.1 p hmem
    obtain ⟨i, u, hi, hui, k, hk, hm'⟩ := (hsup a b hf').mp ⟨p, hab, hmem⟩
    exact zf_orderedPair_unique h hk hab ▸ hbound i hi u hui k hm'
  have hqv : sub q v := cut_sub h hqcut (fun a b ha =>
    (hsup a b (app_fraction hqcut ha).1).mpr ⟨t, q, hnt, hq, ha⟩)
  have hvqe := zf_extensionality h v q (fun p => ⟨hvq p, hqv p⟩)
  subst q
  exact ⟨U, v, hU, pad_union h hz ho hp hu, hv, hsum⟩



def prefixHit (X k : M) : Prop := ∃ r n, mem r X ∧ prefixCode r n k

def coded (X t : M) : Prop :=
  closedCantor X ∧ binary t ∧ ∀ k, nat k → ∀ b,
    app t k b ↔ bit b ∧ (zero b ↔ prefixHit X k)

def piece (A X : M) : Prop :=
  closedCantor X ∧ borel X ∧ ∃ a, binary a ∧ ∀ r, mem r X → lookupDomain A a r

def aboveAt (μ X p : M) : Prop :=
  ∃ a e b, pairCode a e p ∧ app μ X b ∧ app b a e

def attained (A μ p : M) : Prop := ∃ X, piece A X ∧ aboveAt μ X p

def available (A μ p X : M) : Prop :=
  piece A X ∧ (attained A μ p → aboveAt μ X p)

def candidate (A μ q : M) : Prop :=
  ∃ p t, orderedPair q p t ∧ nat p ∧ ∃ X, available A μ p X ∧ coded X t

def selected (A μ S p X : M) : Prop :=
  available A μ p X ∧ ∃ t, app S p t ∧ coded X t

def selectedGraph (A μ S p q : M) : Prop :=
  ∃ X, orderedPair q p X ∧ selected A μ S p X

private theorem dprefixHit {α : Type} (X k : α) :
    Expressible (M := M) (fun valuation => prefixHit (valuation X) (valuation k)) :=
  (dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl X))) (dprefixCode (.inl (.inr ())) (.inr ()) (.inl (.inl k))))))

private theorem dcoded {α : Type} (X t : α) :
    Expressible (M := M) (fun valuation => coded (valuation X) (valuation t)) :=
  (dand (dclosedCantor X) (dand (dbinary t) (dall (dimp (dnat (.inr ())) (dall (Code.diff (dapp (.inl (.inl t)) (.inl (.inr ())) (.inr ())) (dand (dbit (.inr ())) (Code.diff (dzero (.inr ())) (dprefixHit (.inl (.inl X)) (.inl (.inr ())))))))))))

private theorem dpiece {α : Type} (A X : α) :
    Expressible (M := M) (fun valuation => piece (valuation A) (valuation X)) :=
  (dand (dclosedCantor X) (dand (dborel X) (dex (dand (dbinary (.inr ())) (dall (dimp (dmem (.inr ()) (.inl (.inl X))) (dlookupDomain (.inl (.inl A)) (.inl (.inr ())) (.inr ()))))))))

private theorem daboveAt {α : Type} (μ X p : α) :
    Expressible (M := M) (fun valuation => aboveAt (valuation μ) (valuation X) (valuation p)) :=
  (dex (dex (dex (dand (dpairCode (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inl (.inl (.inl p)))) (dand (dapp (.inl (.inl (.inl μ))) (.inl (.inl (.inl X))) (.inr ())) (dapp (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))

private theorem dattained {α : Type} (A μ p : α) :
    Expressible (M := M) (fun valuation => attained (valuation A) (valuation μ) (valuation p)) :=
  (dex (dand (dpiece (.inl A) (.inr ())) (daboveAt (.inl μ) (.inr ()) (.inl p))))

private theorem davailable {α : Type} (A μ p X : α) :
    Expressible (M := M) (fun valuation => available (valuation A) (valuation μ) (valuation p) (valuation X)) :=
  (dand (dpiece A X) (dimp (dattained A μ p) (daboveAt μ X p)))

private theorem dcandidate {α : Type} (A μ q : α) :
    Expressible (M := M) (fun valuation => candidate (valuation A) (valuation μ) (valuation q)) :=
  (dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dand (dnat (.inl (.inr ()))) (dex (dand (davailable (.inl (.inl (.inl A))) (.inl (.inl (.inl μ))) (.inl (.inl (.inr ()))) (.inr ())) (dcoded (.inr ()) (.inl (.inr ())))))))))

private theorem dselected {α : Type} (A μ S p X : α) :
    Expressible (M := M) (fun valuation => selected (valuation A) (valuation μ) (valuation S) (valuation p) (valuation X)) :=
  (dand (davailable A μ p X) (dex (dand (dapp (.inl S) (.inl p) (.inr ())) (dcoded (.inl X) (.inr ())))))

private theorem dselectedGraph {α : Type} (A μ S p q : α) :
    Expressible (M := M) (fun valuation => selectedGraph (valuation A) (valuation μ) (valuation S) (valuation p) (valuation q)) :=
  (dex (dand (dorderedPair (.inl q) (.inl p) (.inr ())) (dselected (.inl A) (.inl μ) (.inl S) (.inl p) (.inr ()))))



theorem closed_code (h : M ⊨ zf) {X : M} (hx : closedCantor X) : ∃ t, coded X t := by
  have hd : (Set.univ : Set M).Definable₁ L {k | prefixHit X k} :=
    parameters (M := M) (n := 1) (k := 1)
      (dprefixHit (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![X]
  obtain ⟨t, ht, he⟩ := Piece.encode h hd
  exact ⟨t, hx, ht, he⟩

theorem coded.inclusion (h : M ⊨ zf) {X Y t : M} (hx : coded X t) (hy : coded Y t) :
    sub X Y := by
  intro r hr
  by_contra hnot
  have hbr := hx.1.1 r hr
  obtain ⟨n, hn, hmiss⟩ := hy.1.2 r hbr hnot
  obtain ⟨k, hk, _⟩ := prefixCode_total h (hbr.baire h) hn
  obtain ⟨b, hb⟩ := Merge.read_exists hx.2.1 hk.nat
  have hzero := ((hx.2.2 k hk.nat b).mp hb).2.mpr ⟨r, n, hr, hk⟩
  obtain ⟨s, i, hs, he⟩ := ((hy.2.2 k hk.nat b).mp hb).2.mp hzero
  exact hmiss s (hy.1.1 s hs) (Piece.prefix_agrees h he hk) hs

theorem coded.unique (h : M ⊨ zf) {X Y t : M} (hx : coded X t) (hy : coded Y t) :
    X = Y :=
  zf_extensionality h X Y (fun r => ⟨hx.inclusion h hy r, hy.inclusion h hx r⟩)

theorem empty_piece (h : M ⊨ zf) (A : M) {z : M} (hz : zero z) : piece A z := by
  obtain ⟨a, ha, _⟩ := zf_zeroBinary h hz
  refine ⟨⟨fun r hr => (hz r hr).elim, ?_⟩, zf_borel_empty h hz, a, ha,
    fun r hr => (hz r hr).elim⟩
  exact fun _ _ _ => ⟨z, zero.nat h hz, fun x _ _ => hz x⟩

theorem available_exists (h : M ⊨ zf) (A μ p : M) : ∃ X, available A μ p X := by
  by_cases hp : attained A μ p
  · obtain ⟨X, hx, hlt⟩ := hp
    exact ⟨X, hx, fun _ => hlt⟩
  obtain ⟨z, hz⟩ := zf_empty h
  exact ⟨z, empty_piece h A hz, fun he => (hp he).elim⟩

theorem candidates (h : M ⊨ zf) (A μ : M) :
    ∃ R, ∀ p t, app R p t ↔ nat p ∧ ∃ X, available A μ p X ∧ coded X t := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hc⟩ := zf_binaryCarrier h
  obtain ⟨D, hd⟩ := zf_productBound h w C
  have hdef : (Set.univ : Set M).Definable₁ L {q | candidate A μ q} :=
    parameters (M := M) (n := 2) (k := 1)
      (dcandidate (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![A, μ]
  obtain ⟨R, hR⟩ := zf_separation h D hdef
  refine ⟨R, fun p t => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hqt, hm⟩
    obtain ⟨_, p', t', hq, hp, he⟩ := (hR q).mp hm
    obtain ⟨rfl, rfl⟩ := IU822Internal.orderedPair_inj hqt hq
    exact ⟨hp, he⟩
  · rintro ⟨hp, X, hx, ht⟩
    obtain ⟨q, hq⟩ := zf_orderedPair h p t
    have hm := hd q p t ((hw.mem_iff p).mpr hp) ((hc t).mpr ht.2.1) hq
    exact ⟨q, hq, (hR q).mpr ⟨hm, p, t, hq, hp, X, hx, ht⟩⟩



/-- Use countable choice for reals only. Closed sets are recovered inside
the model by uniqueness of their prefix codes and Replacement. -/
theorem chosen_sequence (h : M ⊨ zf) (had : internalAD M) (A μ : M) :
    ∃ F Y, sequenceIn F Y ∧ ∀ p X, nat p → app F p X → available A μ p X := by
  obtain ⟨R, hR⟩ := candidates h A μ
  have ht : ∀ p, nat p → ∃ t, binary t ∧ app R p t := by
    intro p hp
    obtain ⟨X, hx⟩ := available_exists h A μ p
    obtain ⟨t, htc⟩ := closed_code h hx.1.1
    exact ⟨t, htc.2.1, (hR _ _).mpr ⟨hp, X, hx, htc⟩⟩
  obtain ⟨S, w, C, hw, hC, hg, hvalid⟩ := ad_realChoice h had ht
  obtain ⟨Y, hY⟩ := zf_power h C
  have hd : (Set.univ : Set M).Definable₂ L {q | selectedGraph A μ S q.1 q.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dselectedGraph (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![A, μ, S]
  have hf : ∀ p, mem p w → ∃! X, selected A μ S p X := by
    intro p hp
    obtain ⟨t, hst, _⟩ := hg.2 p hp
    obtain ⟨_, X, hx, hc⟩ := (hR p t).mp (hvalid p t hst)
    refine ⟨X, ⟨hx, t, hst, hc⟩, ?_⟩
    rintro Z ⟨_, u, hu, hcu⟩
    have eq := app_unique hg hst hu
    subst u
    exact hcu.unique h hc
  have hy : ∀ p X, mem p w → selected A μ S p X → mem X Y := by
    intro p X _ hh
    exact (hY X).mpr (fun r hr => (hC r).mpr (hh.1.1.1.1 r hr))
  obtain ⟨F, gF, eF⟩ := CodeChoice.replaceGraph h w Y (selected A μ S) hd hf hy
  exact ⟨F, Y, ⟨w, hw, gF⟩, fun p X hp hx => ((eF p X ((hw.mem_iff _).mpr hp)).mp hx).1⟩

theorem chosen_union (h : M ⊨ zf) (had : internalAD M) (A μ : M) :
    ∃ c U, binary c ∧ borel U ∧ (∀ r, mem r U → lookupDomain A c r) ∧
      ∀ p, nat p → attained A μ p → ∃ X, piece A X ∧ sub X U ∧ aboveAt μ X p := by
  obtain ⟨F, Y, hf, hadm⟩ := chosen_sequence h had A μ
  obtain ⟨c, U, hc, hu, hlu⟩ := ad_lookup_union (A := A) h had hf
    (fun n X hn hx => (hadm n X hn hx).1.2.2)
  obtain ⟨V, hV, hvu⟩ := zf_borel_union h hf (fun n X hn hx => (hadm n X hn hx).1.2.1)
  have evu := zf_extensionality h V U (fun r => (hvu r).trans (hu r).symm)
  subst V
  refine ⟨c, U, hc, hV, hlu, ?_⟩
  obtain ⟨w, hw, g⟩ := hf
  intro p hp hatt
  obtain ⟨X, hx, _⟩ := g.2 p ((hw.mem_iff _).mpr hp)
  have hh := hadm p X hp hx
  exact ⟨X, hh.1, fun r hr => (hu r).mpr ⟨p, X, hp, hx, hr⟩, hh.2 hatt⟩

theorem piece.union (h : M ⊨ zf) {A X Y U : M} (hx : piece A X) (hy : piece A Y)
    (hU : borel U) (hu : ∀ r, mem r U ↔ mem r X ∨ mem r Y) : piece A U := by
  refine ⟨⟨hU.1, ?_⟩, hU, ?_⟩
  · intro r hr hmiss
    obtain ⟨n, hn, hnx⟩ := hx.1.2 r hr (fun he => hmiss ((hu _).mpr (Or.inl he)))
    obtain ⟨m, hm, hmy⟩ := hy.1.2 r hr (fun he => hmiss ((hu _).mpr (Or.inr he)))
    rcases comparable h hn hm with hle | hlt
    · refine ⟨m, hm, fun t ht hag he => ?_⟩
      exact ((hu _).mp he).elim (hnx _ ht (agrees_shorten hag (hle.subset h hm))) (hmy _ ht hag)
    · refine ⟨n, hn, fun t ht hag he => ?_⟩
      exact ((hu _).mp he).elim (hnx _ ht hag)
        (hmy _ ht (agrees_shorten hag (fun i hi => nat.transitive h hn m i hlt hi)))
  · obtain ⟨a, ha, hla⟩ := hx.2.2
    obtain ⟨b, hb, hlb⟩ := hy.2.2
    obtain ⟨j, hj⟩ := zf_interleave h ha hb
    refine ⟨j, hj.1, fun r hr => ?_⟩
    rcases (hu _).mp hr with he | he
    · exact lookupDomain.mono h (hla _ he) (hj.left h)
    · exact lookupDomain.mono h (hlb _ he) (hj.right h)



def lower (A μ e a : M) : Prop := ∃ X x, piece A X ∧ app μ X x ∧ app x a e

private theorem dlower {α : Type} (A μ e a : α) :
    Expressible (M := M) (fun valuation => lower (valuation A) (valuation μ) (valuation e) (valuation a)) :=
  (dex (dex (dand (dpiece (.inl (.inl A)) (.inl (.inr ()))) (dand (dapp (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (dapp (.inr ()) (.inl (.inl a)) (.inl (.inl e)))))))


/-- Each attainable rational threshold has a witness inside U. Adding a
positive piece outside U would therefore increase every attainable numerator
at one common denominator. Internal induction reaches the impossible bound
e/e, even when e is nonstandard. -/
theorem no_positive_piece (h : M ⊨ zf) {A μ U Y y : M} (hm : borelProbability μ)
    (hsel : ∀ p, nat p → attained A μ p → ∃ X, piece A X ∧ sub X U ∧ aboveAt μ X p)
    (hY : piece A Y) (hy : app μ Y y) (hpos : ¬zero y) (hdis : ∀ r, mem r U → ¬mem r Y) :
    False := by
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h z
  obtain ⟨t, ht⟩ := zf_succ h o
  have hnt := nat.succ h (nat.succ h (zero.nat h hz) ho) ht
  have hc := cut_of_value hm hy
  obtain ⟨e, hf, hy2⟩ := positive_scale h hc hpos hnt
  have hne := hf.2.1
  have hd : (Set.univ : Set M).Definable₁ L {a | lower A μ e a} :=
    parameters (M := M) (n := 3) (k := 1)
      (dlower (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![A, μ, e]
  have he : lower A μ e e := by
    refine zf_induction h hd ?_ ?_ e hne
    · intro j hj
      have hje : mem j e := by
        rcases zero_le h hj hne with hm' | heq
        · exact hm'
        · exact (hf.2.2 (heq ▸ hj)).elim
      obtain ⟨k, htk⟩ := zf_mul h hnt hne
      have hek := mul_lower h (fun he => he o ht.self) htk
      have hjk := hek.subset h htk.nat.2.2 j hje
      exact ⟨Y, y, hY, hy, (hc.2 _ _ ⟨zero.nat h hj, hf.2⟩).mpr
        ⟨t, e, hf, hy2, j, k, zero_mul h hj hne, htk, hjk⟩⟩
    · intro a b ha ih hab
      change lower A μ e a at ih
      obtain ⟨X, x, hX, hx, hxa⟩ := ih
      obtain ⟨p, hp⟩ := pairCode_total h ha hne
      have hgot : attained A μ p := ⟨X, hX, a, e, x, hp, hx, hxa⟩
      obtain ⟨X', hX', hsub, a', e', x', hp', hx', hxa'⟩ := hsel p hp.2.2.1 hgot
      obtain ⟨rfl, rfl⟩ := pairCode.inj h hp hp'
      obtain ⟨W, v, hw, hun, hv, hs⟩ := two_term h hm hx' hy (fun r hr => hdis r (hsub r hr))
      have hnb := nat.succ h ha hab
      obtain ⟨d, hbd⟩ := zf_succ h b
      have hnd := nat.succ h hnb hbd
      have hadd := zf_add_succ h (zf_add_succ h (zf_add_zero h ha hz) ho hab) ht hbd
      obtain ⟨s, hbs⟩ := zf_mul h hnb hne
      obtain ⟨l, hdl⟩ := zf_mul h hnd hne
      have hlt : ratioLT b e d e := ⟨s, l, hbs, hdl, mul_strict h hbd hbs hdl hf.2.2⟩
      exact ⟨W, v, hX'.union h hY hw hun, hv, (hs b e ⟨hnb, hf.2⟩).mpr
        ⟨a, t, e, d, ⟨ha, hf.2⟩, hf, Or.inr hxa', Or.inr hy2, hadd, hlt⟩⟩
  obtain ⟨_, _, _, hv, hee⟩ := he
  exact zf_no_mem_self h e (app_fraction (cut_of_value hm hv) hee).2


end Maximal

/-- A positive closed lookup piece in each positive Borel set suffices
to assemble a single oracle on a Borel set of completed full measure. -/
theorem ad_maximal_lookup (h : M ⊨ zf) (had : internalAD M) {A μ : M}
    (hm : borelProbability μ)
    (hpiece : ∀ B v, borel B → app μ B v → ¬zero v →
      ∃ X x a, closedCantor X ∧ sub X B ∧ app μ X x ∧ ¬zero x ∧ binary a ∧
        ∀ r, mem r X → lookupDomain A a r) :
    ∃ c E, binary c ∧ conull μ E ∧ ∀ r, mem r E → lookupDomain A c r := by
  obtain ⟨c, E, hc, hE, hl, hs⟩ := Maximal.chosen_union h had A μ
  refine ⟨c, E, hc, ?_, hl⟩
  by_contra hne
  obtain ⟨B, v, hb, hcomp, hv, _, _, _, _, _, _, _, p, _, hp⟩ :=
    hm.positive_remainder hE hne
  obtain ⟨Y, y, a, hy, hsub, hmY, hpos, hba, hlookup⟩ :=
    hpiece B v hb hv (fun hz => hz p hp)
  exact Maximal.no_positive_piece h hm hs
    ⟨hy, Maximal.borel_of_value hm hmY, a, hba, hlookup⟩ hmY hpos
    (fun r hr hu => ((hcomp r).mp (hsub r hu)).2 hr)

/-- Version using a continuous winning-record graph on each positive
closed piece. Its lookup table is produced by the internal prefix search. -/
theorem ad_maximal_continuous (h : M ⊨ zf) (had : internalAD M) {A μ : M}
    (hm : borelProbability μ)
    (hpiece : ∀ B v, borel B → app μ B v → ¬zero v →
      ∃ X x R C, closedCantor X ∧ sub X B ∧ app μ X x ∧ ¬zero x ∧ graph R X C ∧
        (∀ r w, mem r X → app R r w → winningCode A r w) ∧ pieceContinuous X R) :
    ∃ c E, binary c ∧ conull μ E ∧ ∀ r, mem r E → lookupDomain A c r := by
  refine ad_maximal_lookup h had hm ?_
  intro B v hb hv hp
  obtain ⟨X, x, R, C, hX, hsub, hmX, hpos, hg, hwin, hcont⟩ := hpiece B v hb hv hp
  obtain ⟨a, ha, hlook⟩ := zf_piece h hX.1 hg hwin hcont
  exact ⟨X, x, a, hX, hsub, hmX, hpos, ha, hlook⟩

end IU822Internal

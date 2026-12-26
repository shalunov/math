import IU822Carrier
import IU822Probability

/-!
Internal arithmetic. Each induction uses separation on the least inductive
set of the structure. The traces are internal Kuratowski graphs.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code
universe u
variable {M : Type u} [L.Structure M]

theorem zf_no_mem_self (h : M ⊨ zf) (x : M) : ¬mem x x := by
  obtain ⟨p, hp⟩ := zf_pairing h x x
  have hxp := (hp x).mpr (Or.inl rfl)
  obtain ⟨a, ha, ha'⟩ := zf_foundation h p ⟨x, hxp⟩
  have e := ((hp a).mp ha).elim id id
  subst a
  exact fun hx => ha' x hx hxp

theorem zero.nat (h : M ⊨ zf) {x : M} (hx : zero x) : nat x := by
  obtain ⟨w, hw⟩ := zf_omega h
  exact ⟨w, hw, hw.1.mem_zero h hx⟩

theorem nat.succ (h : M ⊨ zf) {x y : M} (hx : nat x) (hy : succ x y) : nat y := by
  obtain ⟨w, hw, hxw⟩ := hx
  exact ⟨w, hw, hw.1.mem_succ h hxw hy⟩

private theorem d_transitive {α : Type} (a : α) :
    Expressible (M := M) (fun v => ∀ y z, mem y (v a) → mem z y → mem z (v a)) :=
  dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl a)))
    (dimp (dmem (.inr ()) (.inl (.inr ()))) (dmem (.inr ()) (.inl (.inl a))))))

private theorem d_mem_nat {α : Type} (a : α) :
    Expressible (M := M) (fun v => ∀ y, mem y (v a) → nat y) :=
  dall (dimp (dmem (.inr ()) (.inl a)) (dnat (.inr ())))

private theorem d_add_total {α : Type} (x a : α) :
    Expressible (M := M) (fun v => ∃ z, add (v x) (v a) z) :=
  dex (dadd (.inl x) (.inl a) (.inr ()))

theorem nat.transitive (h : M ⊨ zf) {x : M} (hx : nat x) :
    ∀ y z, mem y x → mem z y → mem z x := by
  let P : Set M := {a | ∀ y z, mem y a → mem z y → mem z a}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 0) (k := 1)
      (d_transitive (α := Fin 0 ⊕ Fin 1) (.inr 0))
      Fin.elim0
  refine zf_induction h hd ?_ ?_ x hx
  · exact fun e he y _ hy => (he y hy).elim
  · intro a b _ ih hs y z hy hz
    apply (hs z).mpr
    rcases (hs y).mp hy with hm | rfl
    · exact .inl (ih y z hm hz)
    · exact .inl hz

theorem nat.mem_nat (h : M ⊨ zf) {x : M} (hx : nat x) :
    ∀ y, mem y x → nat y := by
  let P : Set M := {a | ∀ y, mem y a → nat y}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 0) (k := 1)
      (d_mem_nat (α := Fin 0 ⊕ Fin 1) (.inr 0)) Fin.elim0
  refine zf_induction h hd ?_ ?_ x hx
  · exact fun e he y hy => (he y hy).elim
  · intro a b ha ih hs y hy
    rcases (hs y).mp hy with hm | rfl
    · exact ih y hm
    · exact ha

theorem succ.self {x y : M} (hs : succ x y) : mem x y := (hs x).mpr (Or.inr rfl)

theorem graph.extend (h : M ⊨ zf) {f d d' c y : M} (hf : graph f d c)
    (hs : succ d d') (hy : mem y c) :
    ∃ g, graph g d' c ∧ app g d y ∧ ∀ i z, app f i z → app g i z := by
  obtain ⟨p, hp⟩ := zf_orderedPair h d y
  obtain ⟨g, hg⟩ := zf_insert h p f
  have hnew : app g d y := ⟨p, hp, (hg _).mpr (Or.inr rfl)⟩
  have hold : ∀ i z, app f i z → app g i z := by
    rintro i z ⟨q, hq, hqf⟩
    exact ⟨q, hq, (hg q).mpr (.inl hqf)⟩
  have cases_g : ∀ i z, app g i z → app f i z ∨ i = d ∧ z = y := by
    rintro i z ⟨q, hq, hqg⟩
    rcases (hg q).mp hqg with hqf | rfl
    · exact .inl ⟨q, hq, hqf⟩
    · exact .inr (orderedPair_inj hq hp)
  refine ⟨g, ⟨?_, ?_⟩, hnew, hold⟩
  · intro q hq
    rcases (hg q).mp hq with hqf | rfl
    · obtain ⟨i, z, hi, hz, hq'⟩ := hf.1 q hqf
      exact ⟨i, z, (hs i).mpr (.inl hi), hz, hq'⟩
    · exact ⟨d, y, hs.self, hy, hp⟩
  · intro i hi
    rcases (hs i).mp hi with hid | rfl
    · obtain ⟨z, hz, hu⟩ := hf.2 i hid
      refine ⟨z, hold i z hz, fun w hw => ?_⟩
      rcases cases_g i w hw with hfw | ⟨rfl, _⟩
      · exact hu w hfw
      · exact (zf_no_mem_self h _ hid).elim
    · refine ⟨y, hnew, fun w hw => ?_⟩
      rcases cases_g _ w hw with hfw | he
      · exact (zf_no_mem_self h _ (app_typed hf hfw).1).elim
      · exact he.2

theorem add.nat {x y z : M} (ha : add x y z) : nat x ∧ nat y ∧ nat z := by
  obtain ⟨w, _, _, _, hw, hx, hy, hz, _⟩ := ha
  exact ⟨⟨w, hw, hx⟩, ⟨w, hw, hy⟩, ⟨w, hw, hz⟩⟩

theorem mul.nat {x y z : M} (ha : mul x y z) : nat x ∧ nat y ∧ nat z := by
  obtain ⟨w, _, _, _, hw, hx, hy, hz, _⟩ := ha
  exact ⟨⟨w, hw, hx⟩, ⟨w, hw, hy⟩, ⟨w, hw, hz⟩⟩

private theorem first_trace (h : M ⊨ zf) {e w x : M} (he : zero e) (hx : mem x w) :
    ∃ n f, succ e n ∧ graph f n w ∧ app f e x := by
  obtain ⟨n, hn⟩ := zf_succ h e
  have hg : graph e e w := ⟨fun p hp => (he p hp).elim, fun i hi => (he i hi).elim⟩
  obtain ⟨f, hf, hfx, _⟩ := hg.extend h hn hx
  exact ⟨n, f, hn, hf, hfx⟩

theorem zf_add_zero (h : M ⊨ zf) {x e : M} (hx : nat x) (he : zero e) : add x e x := by
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨n, f, hn, hf, hfx⟩ := first_trace h he hxw
  exact ⟨w, n, e, f, hw, hxw, hw.1.mem_zero h he, hxw, hn, he, hf, hfx, hfx,
    fun i hi => (he i hi).elim⟩

theorem zf_add_succ (h : M ⊨ zf) {x y z y' z' : M} (ha : add x y z)
    (hy : succ y y') (hz : succ z z') : add x y' z' := by
  obtain ⟨w, n, e, f, hw, hx, hyw, hzw, hn, he, hf, hf0, hfy, hstep⟩ := ha
  have en := zf_succ_unique h hn hy
  subst n
  obtain ⟨n', hn'⟩ := zf_succ h y'
  have hz'w := hw.1.mem_succ h hzw hz
  obtain ⟨g, hg, hgy', hold⟩ := hf.extend h hn' hz'w
  refine ⟨w, n', e, g, hw, hx, hw.1.mem_succ h hyw hy, hz'w, hn', he, hg,
    hold _ _ hf0, hgy', fun i hi => ?_⟩
  rcases (hy i).mp hi with hm | rfl
  · obtain ⟨j, a, b, hj, ha, hb, hs⟩ := hstep i hm
    exact ⟨j, a, b, hj, hold _ _ ha, hold _ _ hb, hs⟩
  · exact ⟨y', z, z', hy, hold _ _ hfy, hgy', hz⟩

theorem zf_add (h : M ⊨ zf) {x y : M} (hx : nat x) (hy : nat y) : ∃ z, add x y z := by
  let P : Set M := {a | ∃ z, add x a z}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 1) (k := 1)
      (d_add_total (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) (fun _ => x)
  refine zf_induction h hd (fun _ he => ⟨x, zf_add_zero h hx he⟩) ?_ y hy
  rintro a b _ ⟨z, hz⟩ hs
  obtain ⟨z', hs'⟩ := zf_succ h z
  exact ⟨z', zf_add_succ h hz hs hs'⟩

private theorem d_trace_agreement {α : Type} (f g i : α) :
    Expressible (M := M) (fun v => ∀ a b, app (v f) (v i) a → app (v g) (v i) b → a = b) :=
  dall (dall (dimp (dapp (.inl (.inl f)) (.inl (.inl i)) (.inl (.inr ())))
    (dimp (dapp (.inl (.inl g)) (.inl (.inl i)) (.inr ())) (deq (.inl (.inr ())) (.inr ())))))

/-- Compare two runs by induction on the formula of equality at each index.
No external recursion on a represented natural is involved. -/
private theorem trace_unique (h : M ⊨ zf) {y n e f g w x : M}
    (hy : nat y) (hn : succ y n) (he : zero e) (hf : graph f n w) (hg : graph g n w)
    (hfx : app f e x) (hgx : app g e x)
    (R : M → M → Prop) (hu : ∀ a b c, R a b → R a c → b = c)
    (sf : ∀ i, mem i y → ∃ j a b, succ i j ∧ app f i a ∧ app f j b ∧ R a b)
    (sg : ∀ i, mem i y → ∃ j a b, succ i j ∧ app g i a ∧ app g j b ∧ R a b) :
    ∀ a b, app f y a → app g y b → a = b := by
  let P : Set M := {i | ∀ a b, app f i a → app g i b → a = b}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 2) (k := 1)
      (d_trace_agreement (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![f,g]
  refine zf_induction h hd ?_ ?_ y hy
  · intro z hz a b ha hb
    have ez := zf_zero_unique h he hz
    subst z
    exact (app_unique hf ha hfx).trans (app_unique hg hgx hb)
  · intro i j _ ih hs a b ha hb
    have hj := (app_typed hf ha).1
    have hi : mem i y := by
      rcases (hn j).mp hj with hjy | rfl
      · exact hy.transitive h j i hjy hs.self
      · exact hs.self
    obtain ⟨k, c, d, hk, hc, hd, hcd⟩ := sf i hi
    obtain ⟨l, u, v, hl, hu', hv, huv⟩ := sg i hi
    have ek := zf_succ_unique h hs hk
    have el := zf_succ_unique h hs hl
    have ec : c = u := ih c u hc hu'
    subst k l u
    exact (app_unique hf ha hd).trans ((hu c d v hcd huv).trans (app_unique hg hv hb))

theorem zf_add_unique (h : M ⊨ zf) {x y z z' : M} (ha : add x y z) (hb : add x y z') :
    z = z' := by
  obtain ⟨w, n, e, f, hw, _, hy, _, hn, he, hf, hfx, hfz, sf⟩ := ha
  obtain ⟨w', n', e', g, hw', _, _, _, hn', he', hg, hgx, hgz, sg⟩ := hb
  have ew := zf_omega_unique h hw hw'
  have en := zf_succ_unique h hn hn'
  have ee := zf_zero_unique h he he'
  subst w' n' e'
  exact trace_unique h ⟨w, hw, hy⟩ hn he hf hg hfx hgx succ
    (fun _ _ _ => zf_succ_unique h) sf sg _ _ hfz hgz

theorem zf_mul_zero (h : M ⊨ zf) {x e : M} (hx : nat x) (he : zero e) : mul x e e := by
  obtain ⟨w, hw, hxw⟩ := hx
  have hew := hw.1.mem_zero h he
  obtain ⟨n, f, hn, hf, hfx⟩ := first_trace h he hew
  exact ⟨w, n, e, f, hw, hxw, hew, hew, hn, he, hf, hfx, hfx,
    fun i hi => (he i hi).elim⟩

theorem zf_mul_succ (h : M ⊨ zf) {x y z y' z' : M} (ha : mul x y z)
    (hy : succ y y') (hz : add z x z') : mul x y' z' := by
  obtain ⟨w, n, e, f, hw, hx, hyw, _, hn, he, hf, hf0, hfy, hstep⟩ := ha
  have en := zf_succ_unique h hn hy
  subst n
  obtain ⟨n', hn'⟩ := zf_succ h y'
  have hz'w := (hw.mem_iff z').mpr hz.nat.2.2
  obtain ⟨g, hg, hgy', hold⟩ := hf.extend h hn' hz'w
  refine ⟨w, n', e, g, hw, hx, hw.1.mem_succ h hyw hy, hz'w, hn', he, hg,
    hold _ _ hf0, hgy', fun i hi => ?_⟩
  rcases (hy i).mp hi with hm | rfl
  · obtain ⟨j, a, b, hj, ha, hb, hs⟩ := hstep i hm
    exact ⟨j, a, b, hj, hold _ _ ha, hold _ _ hb, hs⟩
  · exact ⟨y', z, z', hy, hold _ _ hfy, hgy', hz⟩

private theorem d_mul_total {α : Type} (x a : α) :
    Expressible (M := M) (fun v => ∃ z, mul (v x) (v a) z) :=
  dex (dmul (.inl x) (.inl a) (.inr ()))

theorem zf_mul (h : M ⊨ zf) {x y : M} (hx : nat x) (hy : nat y) : ∃ z, mul x y z := by
  let P : Set M := {a | ∃ z, mul x a z}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 1) (k := 1)
      (d_mul_total (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) (fun _ => x)
  refine zf_induction h hd (fun e he => ⟨e, zf_mul_zero h hx he⟩) ?_ y hy
  rintro a b _ ⟨z, hz⟩ hs
  obtain ⟨z', hs'⟩ := zf_add h hz.nat.2.2 hx
  exact ⟨z', zf_mul_succ h hz hs hs'⟩

theorem zf_mul_unique (h : M ⊨ zf) {x y z z' : M} (ha : mul x y z) (hb : mul x y z') :
    z = z' := by
  obtain ⟨w, n, e, f, hw, _, hy, _, hn, he, hf, hfx, hfz, sf⟩ := ha
  obtain ⟨w', n', e', g, hw', _, _, _, hn', he', hg, hgx, hgz, sg⟩ := hb
  have ew := zf_omega_unique h hw hw'
  have en := zf_succ_unique h hn hn'
  have ee := zf_zero_unique h he he'
  subst w' n' e'
  exact trace_unique h ⟨w, hw, hy⟩ hn he hf hg hfx hgx (fun a b => add a x b)
    (fun _ _ _ => zf_add_unique h) sf sg _ _ hfz hgz

theorem zf_add_total_unique (h : M ⊨ zf) {x y : M} (hx : nat x) (hy : nat y) :
    ∃! z, add x y z := by
  obtain ⟨z, hz⟩ := zf_add h hx hy
  exact ⟨z, hz, fun _ hz' => zf_add_unique h hz' hz⟩

theorem zf_mul_total_unique (h : M ⊨ zf) {x y : M} (hx : nat x) (hy : nat y) :
    ∃! z, mul x y z := by
  obtain ⟨z, hz⟩ := zf_mul h hx hy
  exact ⟨z, hz, fun _ hz' => zf_mul_unique h hz' hz⟩

end IU822Internal

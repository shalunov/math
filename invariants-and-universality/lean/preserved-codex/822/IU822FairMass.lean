import IU822Internal

/-!
Internal finite content for the fair-coin law. A score is attached to each
binary cylinder, represented by a level and an arbitrary center. It is
constant under change of center and is the average of its two successors.
All scores use one denominator. A cylinder wholly in or outside the coded
set receives respectively the whole denominator or zero.
-/

namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding Budget
open IU822Internal.Maximal
universe u
variable {M : Type u} [L.Structure M]

namespace Fair

def forkAt (i r x y : M) : Prop :=
  ((binary x) ∧ ((binary y) ∧ ((agrees x r i) ∧ ((agrees y r i) ∧ (∃ z, (∃ o, ((zero z) ∧ ((succ z o) ∧ ((app x i z) ∧ (app y i o))))))))))

theorem dforkAt {α : Type} (i r x y : α) :
    Expressible (M := M) (fun valuation => forkAt (valuation i) (valuation r) (valuation x) (valuation y)) :=
  (dand (dbinary x) (dand (dbinary y) (dand (dagrees x r i) (dand (dagrees y r i) (dex (dex (dand (dzero (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dand (dapp (.inl (.inl x)) (.inl (.inl i)) (.inl (.inr ()))) (dapp (.inl (.inl y)) (.inl (.inl i)) (.inr ())))))))))))



def score (T i r a : M) : Prop :=
  ((nat a) ∧ (∃ p, ((orderedPair p i r) ∧ (app T p a))))

theorem dscore {α : Type} (T i r a : α) :
    Expressible (M := M) (fun valuation => score (valuation T) (valuation i) (valuation r) (valuation a)) :=
  (dand (dnat a) (dex (dand (dorderedPair (.inr ()) (.inl i) (.inl r)) (dapp (.inl T) (.inr ()) (.inl a)))))



def flat (C i r : M) : Prop :=
  (∀ t, ((binary t) → ((agrees t r i) → ((mem t C) ↔ (mem r C)))))

theorem dflat {α : Type} (C i r : α) :
    Expressible (M := M) (fun valuation => flat (valuation C) (valuation i) (valuation r)) :=
  (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl r) (.inl i)) (Code.diff (dmem (.inr ()) (.inl C)) (dmem (.inl r) (.inl C))))))



def shade (C r a d : M) : Prop :=
  (((mem r C) ∧ (a = d)) ∨ ((¬ (mem r C)) ∧ (zero a)))

theorem dshade {α : Type} (C r a d : α) :
    Expressible (M := M) (fun valuation => shade (valuation C) (valuation r) (valuation a) (valuation d)) :=
  (dor (dand (dmem r C) (deq a d)) (dand (dnot (dmem r C)) (dzero a)))



def meanAt (T i r a : M) : Prop :=
  (∀ j, (∀ x, (∀ y, (∀ u, (∀ v, ((succ i j) → ((forkAt i r x y) → ((score T j x u) → ((score T j y v) → (∃ b, ((add a a b) ∧ (add u v b))))))))))))

theorem dmeanAt {α : Type} (T i r a : α) :
    Expressible (M := M) (fun valuation => meanAt (valuation T) (valuation i) (valuation r) (valuation a)) :=
  (dall (dall (dall (dall (dall (dimp (dsucc (.inl (.inl (.inl (.inl (.inl i))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dimp (dforkAt (.inl (.inl (.inl (.inl (.inl i))))) (.inl (.inl (.inl (.inl (.inl r))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dimp (dscore (.inl (.inl (.inl (.inl (.inl T))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dimp (dscore (.inl (.inl (.inl (.inl (.inl T))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())) (dex (dand (dadd (.inl (.inl (.inl (.inl (.inl (.inl a)))))) (.inl (.inl (.inl (.inl (.inl (.inl a)))))) (.inr ())) (dadd (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))))))))



def node (C T d i r a : M) : Prop :=
  ((score T i r a) ∧ ((leN a d) ∧ ((∀ b, ((score T i r b) → (b = a))) ∧ ((∀ t, ((binary t) → ((agrees t r i) → (score T i t a)))) ∧ (((flat C i r) → (shade C r a d)) ∧ (meanAt T i r a))))))

theorem dnode {α : Type} (C T d i r a : α) :
    Expressible (M := M) (fun valuation => node (valuation C) (valuation T) (valuation d) (valuation i) (valuation r) (valuation a)) :=
  (dand (dscore T i r a) (dand (dleN a d) (dand (dall (dimp (dscore (.inl T) (.inl i) (.inl r) (.inr ())) (deq (.inr ()) (.inl a)))) (dand (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl r) (.inl i)) (dscore (.inl T) (.inl i) (.inr ()) (.inl a))))) (dand (dimp (dflat C i r) (dshade C r a d)) (dmeanAt T i r a))))))



def tree (C T d m : M) : Prop :=
  (∀ i, (∀ r, ((nat i) → ((leN m i) → ((binary r) → (∃ a, (node C T d i r a)))))))

theorem dtree {α : Type} (C T d m : α) :
    Expressible (M := M) (fun valuation => tree (valuation C) (valuation T) (valuation d) (valuation m)) :=
  (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dleN (.inl (.inl m)) (.inl (.inr ()))) (dimp (dbinary (.inr ())) (dex (dnode (.inl (.inl (.inl C))) (.inl (.inl (.inl T))) (.inl (.inl (.inl d))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))))))



def mass (C a d : M) : Prop :=
  fraction a d ∧ leN a d ∧ (∃ q, banCode q C) ∧
    ∃ z T r, zero z ∧ binary r ∧ tree C T d z ∧ score T z r a

end Fair
open Fair

theorem Code.dmass {α : Type} (C a d : α) :
    Expressible (M := M) (fun valuation => mass (valuation C) (valuation a) (valuation d)) :=
  (dand (dfraction a d) (dand (dleN a d) (dand (dex (dbanCode (.inr ()) (.inl C))) (dex (dex (dex (dand (dzero (.inl (.inl (.inr ())))) (dand (dbinary (.inr ())) (dand (dtree (.inl (.inl (.inl C))) (.inl (.inr ())) (.inl (.inl (.inl d))) (.inl (.inl (.inr ())))) (dscore (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inl (.inl a)))))))))))))


namespace Fair


theorem mass.typed (_h : M ⊨ zf) {C a d : M} (hm : mass C a d) :
    fraction a d ∧ (mem a d ∨ a = d) ∧ ∃ q, banCode q C :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem extend_bit (h : M ⊨ zf) {i r b : M} (hi : nat i) (hr : binary r) (hb : bit b) :
    ∃ x, binary x ∧ agrees x r i ∧ app x i b := by
  obtain ⟨p, hp, _⟩ := zf_playPrefix h (hr.baire h) hi
  obtain ⟨w, hw, hiw, gp⟩ := hp.1
  obtain ⟨j, hj⟩ := zf_succ h i
  obtain ⟨q, gq, hq, hkeep⟩ := gp.extend h hj (Oracle.bit_mem_omega h hw hb)
  have ht : shortBits q j := by
    refine ⟨⟨w, hw, hw.1.mem_succ h hiw hj, gq⟩, ?_⟩
    intro k a ha
    rcases (hj k).mp (app_typed gq ha).1 with hk | rfl
    · obtain ⟨_, _, _, ht', gr⟩ := hr
      have har := (hp.2 k hk a).mp ((gp.mono_agreement gq hkeep hk a).mpr ha)
      exact (ht' a).mp (app_typed gr har).2
    · exact app_unique gq hq ha ▸ hb
  obtain ⟨x, hx, hxp⟩ := ht.extend h
  refine ⟨x, hx, ?_, (hxp.2 i hj.self b).mp hq⟩
  intro k hk a
  exact (hxp.2 k ((hj k).mpr (.inl hk)) a).symm.trans
    ((gp.mono_agreement gq hkeep hk a).symm.trans (hp.2 k hk a))

theorem fork_exists (h : M ⊨ zf) {i r : M} (hi : nat i) (hr : binary r) :
    ∃ x y, forkAt i r x y := by
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h z
  obtain ⟨x, hx, hxa, hxb⟩ := extend_bit h hi hr (b := z) (.inl hz)
  obtain ⟨y, hy, hya, hyb⟩ := extend_bit h hi hr (b := o) (.inr ⟨z, hz, ho⟩)
  exact ⟨x, y, hx, hy, hxa, hya, z, o, hz, ho, hxb, hyb⟩

theorem forkAt.move {i r t x y : M} (hf : forkAt i r x y) (ha : agrees t r i) :
    forkAt i t x y :=
  ⟨hf.1, hf.2.1, agrees_trans hf.2.2.1 (agrees_symm ha),
    agrees_trans hf.2.2.2.1 (agrees_symm ha), hf.2.2.2.2⟩

theorem forkAt.same (h : M ⊨ zf) {i j r x y t u : M} (hf : forkAt i r x y)
    (hg : forkAt i r t u) (hj : succ i j) : agrees t x j ∧ agrees u y j := by
  obtain ⟨hx, hy, hx', hy', z, o, hz, ho, hxz, hyo⟩ := hf
  obtain ⟨ht, hu, ht', hu', z', o', hz', ho', htz, huo⟩ := hg
  have ez := zf_zero_unique h hz' hz
  subst z'
  have eo := zf_succ_unique h ho' ho
  subst o'
  constructor
  · intro k hk a
    rcases (hj k).mp hk with he | rfl
    · exact (ht' k he a).trans (hx' k he a).symm
    · exact CodeChoice.eq_move (ht.baire h) (hx.baire h) htz hxz a
  · intro k hk a
    rcases (hj k).mp hk with he | rfl
    · exact (hu' k he a).trans (hy' k he a).symm
    · exact CodeChoice.eq_move (hu.baire h) (hy.baire h) huo hyo a

theorem flat.above {C i j r t : M} (hf : flat C i r) (ht : binary t)
    (ha : agrees t r i) (hs : sub i j) : flat C j t := by
  intro x hx hx'
  exact (hf x hx (agrees_trans (agrees_shorten hx' hs) ha)).trans (hf t ht ha).symm

theorem tree.get {C T d m i r a : M} (ht : tree C T d m)
    (hi : nat i) (hle : leN m i) (hr : binary r) (ha : score T i r a) :
    node C T d i r a := by
  obtain ⟨v, hn⟩ := ht _ _ hi hle hr
  exact (hn.2.2.1 _ ha).symm ▸ hn



def entry (R : M → M → M → Prop) (q : M) : Prop :=
  ∃ p i r a, orderedPair q p a ∧ orderedPair p i r ∧ R i r a

theorem form_scores (h : M ⊨ zf) (R : M → M → M → Prop)
    (hd : (Set.univ : Set M).Definable₁ L {q | entry R q}) :
    ∃ T, ∀ i r a, nat i → binary r → (score T i r a ↔ nat a ∧ R i r a) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨B, hb⟩ := zf_binaryCarrier h
  obtain ⟨P, hp⟩ := zf_productBound h w B
  obtain ⟨Q, hq⟩ := zf_productBound h P w
  obtain ⟨T, ht⟩ := zf_separation h Q hd
  refine ⟨T, ?_⟩
  intro i r a hi hr
  constructor
  · rintro ⟨ha, p, hpi, q, hqp, hqt⟩
    obtain ⟨_, p', i', r', a', hq', hp', hR⟩ := (ht q).mp hqt
    obtain ⟨rfl, rfl⟩ := IU822Internal.orderedPair_inj hqp hq'
    obtain ⟨rfl, rfl⟩ := IU822Internal.orderedPair_inj hpi hp'
    exact ⟨ha, hR⟩
  · rintro ⟨ha, hR⟩
    obtain ⟨p, hpi⟩ := zf_orderedPair h i r
    obtain ⟨q, hqp⟩ := zf_orderedPair h p a
    have hpm := hp p i r ((hw.mem_iff _).mpr hi) ((hb r).mpr hr) hpi
    have hqm := hq q p a hpm ((hw.mem_iff _).mpr ha) hqp
    exact ⟨ha, p, hpi, q, hqp, (ht q).mpr ⟨hqm, p, i, r, a, hqp, hpi, hR⟩⟩

def paintEntry (C d q : M) : Prop := entry (fun _ r a => shade C r a d) q

private theorem dpaintEntry {α : Type} (C d q : α) :
    Expressible (M := M) (fun valuation => paintEntry (valuation C) (valuation d) (valuation q)) :=
  (dex (dex (dex (dex (dand (dorderedPair (.inl (.inl (.inl (.inl q)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dand (dorderedPair (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dshade (.inl (.inl (.inl (.inl C)))) (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inl d)))))))))))



theorem shade.unique (h : M ⊨ zf) {C r a b d : M} (ha : shade C r a d)
    (hb : shade C r b d) : a = b := by
  rcases ha with ⟨hm, rfl⟩ | ⟨hm, hz⟩
  · exact hb.elim (fun h' => h'.2.symm) (fun h' => (h'.1 hm).elim)
  · exact hb.elim (fun h' => (hm h'.1).elim) (fun h' => zf_zero_unique h hz h'.2)

theorem shade.transport {C r t a d : M} (ha : shade C r a d)
    (he : mem t C ↔ mem r C) : shade C t a d :=
  ha.elim (fun p => .inl ⟨he.mpr p.1, p.2⟩) (fun p => .inr ⟨fun x => p.1 (he.mp x), p.2⟩)

theorem paint (h : M ⊨ zf) {C m d : M} (_hm : nat m) (hd : nat d)
    (hc : Batches.constantOn C m) : ∃ T, tree C T d m := by
  have hdef : (Set.univ : Set M).Definable₁ L {q | paintEntry C d q} :=
    parameters (M := M) (n := 2) (k := 1)
      (dpaintEntry (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![C, d]
  obtain ⟨T, he⟩ := form_scores h (fun _ r a => shade C r a d) hdef
  refine ⟨T, ?_⟩
  intro i r hi hle hr
  have hf : flat C i r := by
    intro t ht ha
    have ag := agrees_shorten ha (hle.subset h hi)
    exact ⟨fun ht' => hc _ _ ht' hr (agrees_symm ag), fun hr' => hc _ _ hr' ht ag⟩
  have hex : ∃ a, nat a ∧ leN a d ∧ shade C r a d := by
    by_cases hr' : mem r C
    · exact ⟨d, hd, .inr rfl, .inl ⟨hr', rfl⟩⟩
    obtain ⟨z, hz⟩ := zf_empty h
    exact ⟨z, zero.nat h hz, Maximal.zero_le h hz hd, .inr ⟨hr', hz⟩⟩
  obtain ⟨a, ha, had, hs⟩ := hex
  refine ⟨a, (he i r a hi hr).mpr ⟨ha, hs⟩, had,
    fun b hb => shade.unique h ((he i r b hi hr).mp hb).2 hs,
    fun t ht hag => (he i t a hi ht).mpr ⟨ha, hs.transport (hf t ht hag)⟩,
    fun _ => hs, ?_⟩
  intro j x y u v hj hxy hu hv
  have hjn := hi.succ h hj
  have eu := shade.unique h ((he j x u hjn hxy.1).mp hu).2
    (hs.transport (hf x hxy.1 hxy.2.2.1))
  have ev := shade.unique h ((he j y v hjn hxy.2.1).mp hv).2
    (hs.transport (hf y hxy.2.1 hxy.2.2.2.1))
  subst u v
  obtain ⟨b, hb⟩ := zf_add h ha ha
  exact ⟨b, hb, hb⟩



def raiseAt (T m j i r a : M) : Prop :=
  (((i = m) ∧ (∃ x, (∃ y, (∃ u, (∃ v, ((forkAt i r x y) ∧ ((score T j x u) ∧ ((score T j y v) ∧ (add u v a))))))))) ∨ ((¬ (i = m)) ∧ (∃ b, ((score T i r b) ∧ (add b b a)))))

theorem draiseAt {α : Type} (T m j i r a : α) :
    Expressible (M := M) (fun valuation => raiseAt (valuation T) (valuation m) (valuation j) (valuation i) (valuation r) (valuation a)) :=
  (dor (dand (deq i m) (dex (dex (dex (dex (dand (dforkAt (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dscore (.inl (.inl (.inl (.inl T)))) (.inl (.inl (.inl (.inl j)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dscore (.inl (.inl (.inl (.inl T)))) (.inl (.inl (.inl (.inl j)))) (.inl (.inl (.inr ()))) (.inr ())) (dadd (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inl a))))))))))))) (dand (dnot (deq i m)) (dex (dand (dscore (.inl T) (.inl i) (.inl r) (.inr ())) (dadd (.inr ()) (.inr ()) (.inl a))))))



def raisedEntry (T m j q : M) : Prop := entry (raiseAt T m j) q

private theorem draisedEntry {α : Type} (T m j q : α) :
    Expressible (M := M) (fun valuation => raisedEntry (valuation T) (valuation m) (valuation j) (valuation q)) :=
  (dex (dex (dex (dex (dand (dorderedPair (.inl (.inl (.inl (.inl q)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dand (dorderedPair (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (draiseAt (.inl (.inl (.inl (.inl T)))) (.inl (.inl (.inl (.inl m)))) (.inl (.inl (.inl (.inl j)))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))))))



def lifts (T S m j : M) : Prop :=
  ∀ i r a, nat i → binary r → (score S i r a ↔ nat a ∧ raiseAt T m j i r a)

theorem lift_exists (h : M ⊨ zf) (T m j : M) : ∃ S, lifts T S m j := by
  have hd : (Set.univ : Set M).Definable₁ L {q | raisedEntry T m j q} :=
    parameters (M := M) (n := 3) (k := 1)
      (draisedEntry (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![T, m, j]
  exact form_scores h (raiseAt T m j) hd

theorem lifts.double {T S m j i r a : M} (hl : lifts T S m j)
    (hi : nat i) (hr : binary r) (hne : i ≠ m) :
    score S i r a ↔ ∃ b, score T i r b ∧ add b b a := by
  rw [hl i r a hi hr]
  constructor
  · rintro ⟨_, ⟨he, _⟩ | ⟨_, hb⟩⟩
    · exact (hne he).elim
    · exact hb
  · rintro ⟨b, hb, ha⟩
    exact ⟨ha.nat.2.2, .inr ⟨hne, b, hb, ha⟩⟩

theorem lifts.root (h : M ⊨ zf) {C d T S m j r x y u v a : M}
    (ht : tree C T d j) (hl : lifts T S m j) (hm : nat m) (hj : succ m j)
    (hr : binary r) (hf : forkAt m r x y) (hu : score T j x u) (hv : score T j y v) :
    score S m r a ↔ add u v a := by
  rw [hl m r a hm hr]
  refine ⟨?_, fun ha => ⟨ha.nat.2.2, .inl ⟨rfl, x, y, u, v, hf, hu, hv, ha⟩⟩⟩
  rintro ⟨_, ⟨_, x', y', u', v', hf', hu', hv', ha⟩ | ⟨he, _⟩⟩
  · obtain ⟨hx, hy⟩ := hf'.same h hf hj
    have hu'' := ht.get (hm.succ h hj) (.inr rfl) hf'.1 hu'
    have hv'' := ht.get (hm.succ h hj) (.inr rfl) hf'.2.1 hv'
    have eu := (ht.get (hm.succ h hj) (.inr rfl) hf.1 hu).2.2.1 _
      (hu''.2.2.2.1 _ hf.1 hx)
    have ev := (ht.get (hm.succ h hj) (.inr rfl) hf.2.1 hv).2.2.1 _
      (hv''.2.2.2.1 _ hf.2.1 hy)
    subst u' v'
    exact ha
  · exact (he rfl).elim

theorem plus_eq {h : M ⊨ zf} {x y : Num h} {z : M}
    (ha : add x.val y.val z) : z = (x + y).val :=
  zf_add_unique h ha (Num.adds _ _)

theorem sum_le (h : M ⊨ zf) {a b d s t : M} (ha : leN a d) (hb : leN b d)
    (hs : add a b s) (ht : add d d t) : leN s t := by
  let x : Num h := ⟨a, hs.nat.1⟩
  let y : Num h := ⟨b, hs.nat.2.1⟩
  let z : Num h := ⟨d, ht.nat.1⟩
  rw [zf_add_unique h hs (Num.adds x y), zf_add_unique h ht (Num.adds z z)]
  exact add_le_add (show x ≤ z from ha) (show y ≤ z from hb)

theorem doubled_sum (h : M ⊨ zf) {a b c x y z w : M}
    (ha : add a a x) (hb : add b b y) (hc : add c c z)
    (ht : add a a w) (hs : add b c w) : ∃ p, add x x p ∧ add y z p := by
  let u : Num h := ⟨a, ha.nat.1⟩
  let v : Num h := ⟨b, hb.nat.1⟩
  let t : Num h := ⟨c, hc.nat.1⟩
  have he : u + u = v + t := Num.ext
    ((zf_add_unique h (Num.adds u u) ht).trans (zf_add_unique h hs (Num.adds v t)))
  rw [zf_add_unique h ha (Num.adds u u), zf_add_unique h hb (Num.adds v v),
    zf_add_unique h hc (Num.adds t t), he]
  refine ⟨_, Num.adds (v+t) (v+t), ?_⟩
  rw [show v + t + (v + t) = v + v + (t + t) by ac_rfl]
  exact Num.adds _ _



theorem shade.sum (h : M ⊨ zf) {C r a b d x e : M} (ha : shade C r a d)
    (hb : shade C r b d) (hx : add a b x) (he : add d d e) : shade C r x e := by
  have eq := ha.unique h hb
  subst b
  rcases ha with ⟨hm, rfl⟩ | ⟨hm, hz⟩
  · exact .inl ⟨hm, zf_add_unique h hx he⟩
  · have ex := zf_add_unique h hx (zf_add_zero h hx.nat.1 hz)
    exact .inr ⟨hm, ex.symm ▸ hz⟩

theorem tree.lift (h : M ⊨ zf) {C T S m j d e : M}
    (ht : tree C T d j) (hl : lifts T S m j) (hm : nat m) (hj : succ m j)
    (he : add d d e) : tree C S e m := by
  intro i r hi hle hr
  rcases hle with hmi | rfl
  · have hne : i ≠ m := fun eq => zf_no_mem_self h i (eq.symm ▸ hmi)
    obtain ⟨a, ha⟩ := ht i r hi (le_step h hi hmi hj) hr
    obtain ⟨b, hb⟩ := zf_add h ha.1.1 ha.1.1
    have hs : score S i r b := (hl.double hi hr hne).mpr ⟨a, ha.1, hb⟩
    refine ⟨b, hs, sum_le h ha.2.1 ha.2.1 hb he, ?_, ?_, ?_, ?_⟩
    · intro t hst
      obtain ⟨u, hu, hut⟩ := (hl.double hi hr hne).mp hst
      rw [ha.2.2.1 _ hu] at hut
      exact zf_add_unique h hut hb
    · intro t hbt hag
      exact (hl.double hi hbt hne).mpr ⟨a, ha.2.2.2.1 _ hbt hag, hb⟩
    · exact fun hf => (ha.2.2.2.2.1 hf).sum h (ha.2.2.2.2.1 hf) hb he
    · intro k x y u v hk hf hu hv
      have hnk := hi.succ h hk
      have hkm : k ≠ m := fun eq => zf_no_mem_self h m
        (eq ▸ (hk m).mpr (.inl hmi))
      obtain ⟨p, hp, hpu⟩ := (hl.double hnk hf.1 hkm).mp hu
      obtain ⟨q, hq, hqv⟩ := (hl.double hnk hf.2.1 hkm).mp hv
      obtain ⟨w, hw, hw'⟩ := ha.2.2.2.2.2 _ _ _ _ _ hk hf hp hq
      exact doubled_sum h hb hpu hqv hw hw'
  · obtain ⟨x, y, hf⟩ := fork_exists h hm hr
    have hjn := hm.succ h hj
    obtain ⟨a, ha⟩ := ht j x hjn (.inr rfl) hf.1
    obtain ⟨b, hb⟩ := ht j y hjn (.inr rfl) hf.2.1
    obtain ⟨u, hu⟩ := zf_add h ha.1.1 hb.1.1
    have hs : score S m r u := (hl.root h ht hm hj hr hf ha.1 hb.1).mpr hu
    refine ⟨u, hs, sum_le h ha.2.1 hb.2.1 hu he,
      fun t hst => zf_add_unique h ((hl.root h ht hm hj hr hf ha.1 hb.1).mp hst) hu,
      fun t hbt hag => (hl.root h ht hm hj hbt (hf.move hag) ha.1 hb.1).mpr hu, ?_, ?_⟩
    · intro hflat
      have hsub : sub m j := fun z hz => (hj z).mpr (.inl hz)
      have hxa := ha.2.2.2.2.1 (hflat.above hf.1 hf.2.2.1 hsub)
      have hyb := hb.2.2.2.2.1 (hflat.above hf.2.1 hf.2.2.2.1 hsub)
      exact (hxa.transport (hflat _ hf.1 hf.2.2.1).symm).sum h
        (hyb.transport (hflat _ hf.2.1 hf.2.2.2.1).symm) hu he
    · intro k x' y' p q hk hf' hp hq
      have ek := zf_succ_unique h hk hj
      subst k
      have hne : j ≠ m := fun eq => zf_no_mem_self h m (eq ▸ hj.self)
      obtain ⟨l, hsl, hlp⟩ := (hl.double hjn hf'.1 hne).mp hp
      obtain ⟨t, hst, htq⟩ := (hl.double hjn hf'.2.1 hne).mp hq
      have hlt := (hl.root h ht hm hj hr hf' hsl hst).mp hs
      let L : Num h := ⟨l, hsl.1⟩
      let V : Num h := ⟨t, hst.1⟩
      rw [zf_add_unique h hlt (Num.adds L V), zf_add_unique h hlp (Num.adds L L),
        zf_add_unique h htq (Num.adds V V)]
      refine ⟨_, Num.adds (L+V) (L+V), ?_⟩
      rw [show L + V + (L + V) = L + L + (V + V) by ac_rfl]
      exact Num.adds _ _



private theorem d_powers {α : Type} (n : α) :
    Expressible (M := M) (fun v => (∃ d, (twoPower (v n) d))) :=
  (dex (dtwoPower (.inl n) (.inr ())))

private theorem def_powers :
    (Set.univ : Set M).Definable₁ L {n | (∃ d, (twoPower n d))} :=
  parameters (M := M) (n := 0) (k := 1)
    (d_powers (M := M) (α := Fin 0 ⊕ Fin 1)  (.inr 0)) Fin.elim0



theorem twoPower_exists (h : M ⊨ zf) {n : M} (hn : nat n) : ∃ d, twoPower n d := by
  refine zf_induction h def_powers ?_ ?_ n hn
  · intro e he
    obtain ⟨o, ho⟩ := zf_succ h e
    obtain ⟨w, hw⟩ := zf_omega h
    have ge : graph e e w := ⟨fun p hp => (he p hp).elim, fun i hi => (he i hi).elim⟩
    have hn0 := zero.nat h he
    have hn1 := hn0.succ h ho
    obtain ⟨F, gf, hf, _⟩ := ge.extend h ho ((hw.mem_iff _).mpr hn1)
    exact ⟨o, hn0, hn1, o, F, w, e, o, ho, gf, he, ho, hf, hf,
      fun i hi => (he i hi).elim⟩
  · rintro i j hi ⟨d, _, hd, m, F, D, z, o, hm, gf, hz, ho, h0, hfi, hstep⟩ hij
    have em := zf_succ_unique h hm hij
    subst m
    obtain ⟨t, ht⟩ := zf_add h hd hd
    obtain ⟨l, hl⟩ := zf_succ h j
    obtain ⟨B, hb⟩ := zf_insert h t D
    have gf' : graph F j B := by
      refine ⟨?_, gf.2⟩
      intro p hp
      obtain ⟨x, y, hx, hy, hxy⟩ := gf.1 p hp
      exact ⟨x, y, hx, (hb _).mpr (.inl hy), hxy⟩
    obtain ⟨G, gg, hj, keep⟩ := gf'.extend h hl ((hb _).mpr (.inr rfl))
    refine ⟨t, hi.succ h hij, ht.nat.2.2, l, G, B, z, o, hl, gg, hz, ho, keep _ _ h0, hj, ?_⟩
    intro k hk
    rcases (hij _).mp hk with he | rfl
    · obtain ⟨p, a, b, hkp, ha, hb', hab⟩ := hstep k he
      exact ⟨p, a, b, hkp, keep _ _ ha, keep _ _ hb', hab⟩
    · exact ⟨j, d, t, hij, keep _ _ hfi, hj, ht⟩

theorem forkAt.split (h : M ⊨ zf) {i j r x y : M}
    (hf : forkAt i r x y) (hi : nat i) (hj : succ i j) (hr : binary r) :
    (agrees x r j ∧ ¬agrees y r j) ∨ (¬agrees x r j ∧ agrees y r j) := by
  obtain ⟨hx, hy, hx', hy', z, o, hz, ho, hxz, hyo⟩ := hf
  have ne : z ≠ o := fun he => hz z (he.symm ▸ ho.self)
  obtain ⟨w, t, hw, ht, gr⟩ := id hr
  obtain ⟨b, hb, _⟩ := gr.2 i ((hw.mem_iff _).mpr hi)
  rcases (ht _).mp (app_typed gr hb).2 with hbz | ⟨z', hz', hbo⟩
  · have eb := zf_zero_unique h hbz hz
    subst b
    refine .inl ⟨?_, fun hag => ne (app_unique gr hb ((hag i hj.self o).mp hyo))⟩
    intro k hk a
    rcases (hj _).mp hk with he | rfl
    · exact hx' k he a
    · exact CodeChoice.eq_move (hx.baire h) (hr.baire h) hxz hb a
  · have ez := zf_zero_unique h hz' hz
    subst z'
    have eb := zf_succ_unique h hbo ho
    subst b
    refine .inr ⟨fun hag => ne (app_unique gr ((hag i hj.self z).mp hxz) hb), ?_⟩
    intro k hk a
    rcases (hj _).mp hk with he | rfl
    · exact hy' k he a
    · exact CodeChoice.eq_move (hy.baire h) (hr.baire h) hyo hb a

theorem tree.miss {C T d j n r x u : M} (hc : cylinder C r n)
    (hsub : sub j n) (hn : node C T d j x u) (ha : ¬agrees x r j) : zero u := by
  have hm : ∀ t, agrees t x j → ¬mem t C := fun t ht hm =>
    ha (agrees_trans (agrees_symm ht) (agrees_shorten ((hc t).mp hm).2 hsub))
  have hne := hm x (agrees_refl x j)
  have hf : flat C j x := fun t _ ht =>
    ⟨fun he => (hm t ht he).elim, fun he => (hne he).elim⟩
  exact (hn.2.2.2.2.1 hf).elim (fun he => (hne he.1).elim) And.right

theorem tree.cylinder_step (h : M ⊨ zf) {C T S m j n d r o : M}
    (ht : tree C T d j) (hl : lifts T S m j) (hm : nat m) (hj : succ m j)
    (hr : binary r) (hc : cylinder C r n) (hsub : sub j n)
    (hs : score T j r o) : score S m r o := by
  obtain ⟨x, y, hf⟩ := fork_exists h hm hr
  have hjn := hm.succ h hj
  have hro := ht.get hjn (.inr rfl) hr hs
  rcases hf.split h hm hj hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨v, hv⟩ := ht j y hjn (.inr rfl) hf.2.1
    have hxo := hro.2.2.2.1 _ hf.1 ha
    exact (hl.root h ht hm hj hr hf hxo hv.1).mpr
      (zf_add_zero h hs.1 (tree.miss hc hsub hv hb))
  · obtain ⟨u, hu⟩ := ht j x hjn (.inr rfl) hf.1
    have hyo := hro.2.2.2.1 _ hf.2.1 hb
    exact (hl.root h ht hm hj hr hf hu.1 hyo).mpr
      (Maximal.zero_add h (tree.miss hc hsub hu ha) hs.1)



/-- With k more levels to absorb above i, the common denominator is
the kth entry of the doubling trace. A cylinder of the original depth
still has exactly one occupied leaf under its own prefix. -/
def levels (C n F o i : M) : Prop :=
  (∀ k, (∀ d, ((add i k n) → ((app F k d) → ((¬ (zero d)) ∧ (∃ T, ((tree C T d i) ∧ (∀ r, ((binary r) → ((cylinder C r n) → (score T i r o)))))))))))

theorem dlevels {α : Type} (C n F o i : α) :
    Expressible (M := M) (fun valuation => levels (valuation C) (valuation n) (valuation F) (valuation o) (valuation i)) :=
  (dall (dall (dimp (dadd (.inl (.inl i)) (.inl (.inr ())) (.inl (.inl n))) (dimp (dapp (.inl (.inl F)) (.inl (.inr ())) (.inr ())) (dand (dnot (dzero (.inr ()))) (dex (dand (dtree (.inl (.inl (.inl C))) (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl i)))) (dall (dimp (dbinary (.inr ())) (dimp (dcylinder (.inl (.inl (.inl (.inl C)))) (.inr ()) (.inl (.inl (.inl (.inl n))))) (dscore (.inl (.inr ())) (.inl (.inl (.inl (.inl i)))) (.inr ()) (.inl (.inl (.inl (.inl o)))))))))))))))




theorem backward (h : M ⊨ zf) {P : Set M}
    (hd : (Set.univ : Set M).Definable₁ L {i | i ∉ P}) {n z : M} (hz : zero z)
    (hn : nat n) (hb : n ∈ P) (hs : ∀ i j, nat i → succ i j → j ∈ P → i ∈ P) :
    z ∈ P := by
  by_contra he
  have hh : n ∉ P := zf_induction h hd
    (fun i hi => zf_zero_unique h hz hi ▸ he)
    (fun i j hi ih hij hj => ih (hs i j hi hij hj)) n hn
  exact hh hb

theorem add_shift (h : M ⊨ zf) {i j k l n : M} (hij : succ i j)
    (hl : nat l) (hlk : succ l k) (ha : add i k n) : add j l n := by
  obtain ⟨s, hs⟩ := zf_add h ha.nat.1 hl
  obtain ⟨t, ht⟩ := zf_add h (ha.nat.1.succ h hij) hl
  have et := zf_add_unique h (zf_add_succ h hs hlk (JoinProof.succ_left h hij hs ht)) ha
  exact et ▸ ht

theorem make_tree (h : M ⊨ zf) {C n d : M} (hc : Batches.constantOn C n)
    (hd : twoPower n d) :
    ¬zero d ∧ ∃ T, tree C T d (0 : Num h).val ∧
      ∀ r, binary r → cylinder C r n → score T (0 : Num h).val r (1 : Num h).val := by
  obtain ⟨hn, _, m, F, D, z, o, _, gf, hz, ho, h0, hfd, hpow⟩ := hd
  have hno := (zero.nat h hz).succ h ho
  have initial : levels C n F o n := by
    intro k a hk ha
    have hkz : zero k := Classical.byContradiction (fun hnz =>
      zf_no_mem_self h n (sum_strict h hk hnz))
    have ek := zf_zero_unique h hkz hz
    subst k
    have ea := app_unique gf ha h0
    subst a
    obtain ⟨T, ht⟩ := paint h hn hno hc
    refine ⟨fun he => he z ho.self, T, ht, ?_⟩
    intro r hr hcr
    obtain ⟨v, hv⟩ := ht n r hn (.inr rfl) hr
    have hflat : flat C n r := fun t hbt hag =>
      ⟨fun _ => (hcr r).mpr ⟨hr, agrees_refl r n⟩, fun _ => (hcr t).mpr ⟨hbt, hag⟩⟩
    have hm := (hcr r).mpr ⟨hr, agrees_refl r n⟩
    have ev := (hv.2.2.2.2.1 hflat).elim And.right (fun he => (he.1 hm).elim)
    exact ev ▸ hv.1
  have hd' : (Set.univ : Set M).Definable₁ L {i | ¬levels C n F o i} :=
    parameters (M := M) (n := 4) (k := 1)
      (dnot (dlevels (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0)))
      ![C, n, F, o]
  have hroot : levels C n F o z := by
    refine backward h (P := {i | levels C n F o i}) hd' hz hn initial ?_
    intro i j hi hij ih k a hkn hka
    rcases JoinProof.zf_pred h hkn.nat.2.1 with he | ⟨l, hl, hlk⟩
    · have ein := zf_add_unique h (zf_add_zero h hi he) hkn
      subst i
      exact initial k a hkn hka
    have hjln := add_shift h hij hl hlk hkn
    have hin := sum_strict h hkn (fun he => he l hlk.self)
    have hjsub := (le_step h hn hin hij).subset h hn
    have hln : mem l n := by
      let x : Num h := ⟨j, hjln.nat.1⟩
      let y : Num h := ⟨l, hl⟩
      let N : Num h := ⟨n, hn⟩
      have eq : N = x + y := Num.ext (zf_add_unique h hjln (Num.adds x y))
      have hy : y < N := by
        rw [eq, add_comm]
        exact Num.inc y (Num.pos (fun he => he i hij.self))
      exact hy
    obtain ⟨k', u, v, hk', hu, hv, he⟩ := hpow l hln
    have ek := zf_succ_unique h hk' hlk
    subst k'
    have ev := app_unique gf hv hka
    subst v
    obtain ⟨hne, T, ht, ht'⟩ := ih l u hjln hu
    obtain ⟨S, hs⟩ := lift_exists h T i j
    exact ⟨fun ha => ha u (sum_strict h he hne), S, ht.lift h hs hi hij he,
      fun r hr hcr => ht.cylinder_step h hs hi hij hr hcr hjsub (ht' r hr hcr)⟩
  have hfinal := hroot n d (Maximal.zero_add h hz hn) hfd
  have ez := zf_zero_unique h hz (Num.is_zero h)
  subst z
  have eo := zf_succ_unique h ho (0 : Num h).is_next
  subst o
  exact hfinal



theorem mass_exists (h : M ⊨ zf) {q C : M} (hc : banCode q C) : ∃ a d, mass C a d := by
  obtain ⟨n, hn, hmod⟩ := Batches.modulus h hc
  obtain ⟨d, hd⟩ := twoPower_exists h hn
  obtain ⟨hne, T, ht, _⟩ := make_tree h hmod hd
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h (Num.is_zero h)
  obtain ⟨a, ha⟩ := ht _ _ (0 : Num h).ok (.inr rfl) hr
  exact ⟨a, d, ⟨ha.1.1, hd.2.1, hne⟩, ha.2.1, ⟨q, hc⟩,
    _, T, r, Num.is_zero h, hr, ht, ha.1⟩

theorem mass_cylinder (h : M ⊨ zf) {C r n d : M}
    (hr : binary r) (hn : nat n) (hc : cylinder C r n) (hd : twoPower n d) :
    mass C (1 : Num h).val d := by
  obtain ⟨q, _, hq⟩ := zf_ban_cylinder h hr hn hc
  have hmod : Batches.constantOn C n := fun x y hx hy ha =>
    (hc y).mpr ⟨hy, agrees_trans ha ((hc x).mp hx).2⟩
  obtain ⟨hne, T, ht, hscore⟩ := make_tree h hmod hd
  have hs := hscore r hr hc
  have hh := ht.get (0 : Num h).ok (.inr rfl) hr hs
  exact ⟨⟨(1 : Num h).ok, hd.2.1, hne⟩, hh.2.1, ⟨q, hq⟩,
    _, T, r, Num.is_zero h, hr, ht, hs⟩

theorem mass_empty (h : M ⊨ zf) {C : M} (hc : zero C) :
    mass C (0 : Num h).val (1 : Num h).val := by
  obtain ⟨q, _, hq⟩ := zf_emptyBan h hc
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h (Num.is_zero h)
  have hz := Num.is_zero h
  obtain ⟨T, ht⟩ := paint h (C := C) (0 : Num h).ok (1 : Num h).ok
    (fun x _ hx => (hc x hx).elim)
  obtain ⟨a, ha⟩ := ht _ _ (0 : Num h).ok (.inr rfl) hr
  have hflat : flat C (0 : Num h).val r := fun t _ _ =>
    ⟨fun h' => (hc t h').elim, fun h' => (hc r h').elim⟩
  have he := (ha.2.2.2.2.1 hflat).elim (fun he => (hc r he.1).elim) And.right
  exact ⟨Num.frac 0 (0 : Num h).npos, (1 : Num h).nonneg, ⟨q, hq⟩,
    _, T, r, hz, hr, ht, zf_zero_unique h he hz ▸ ha.1⟩



/-- Cross multiplication is carried out by the actual internal operations. -/
def balanced (a b c d e f : M) : Prop :=
  (∃ p, (∃ q, (∃ s, (∃ t, (∃ u, ((mul a d p) ∧ ((mul c b q) ∧ ((add p q s) ∧ ((mul b d t) ∧ ((mul s f u) ∧ (mul e t u)))))))))))

theorem dbalanced {α : Type} (a b c d e f : α) :
    Expressible (M := M) (fun valuation => balanced (valuation a) (valuation b) (valuation c) (valuation d) (valuation e) (valuation f)) :=
  (dex (dex (dex (dex (dex (dand (dmul (.inl (.inl (.inl (.inl (.inl a))))) (.inl (.inl (.inl (.inl (.inl d))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dmul (.inl (.inl (.inl (.inl (.inl c))))) (.inl (.inl (.inl (.inl (.inl b))))) (.inl (.inl (.inl (.inr ()))))) (dand (dadd (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dmul (.inl (.inl (.inl (.inl (.inl b))))) (.inl (.inl (.inl (.inl (.inl d))))) (.inl (.inr ()))) (dand (dmul (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl (.inl f))))) (.inr ())) (dmul (.inl (.inl (.inl (.inl (.inl e))))) (.inl (.inr ())) (.inr ()))))))))))))



def columns (X Y Z b d f i : M) : Prop :=
  (∀ r, (∀ a, (∀ c, (∀ e, ((binary r) → ((score X i r a) → ((score Y i r c) → ((score Z i r e) → (balanced a b c d e f)))))))))

theorem dcolumns {α : Type} (X Y Z b d f i : α) :
    Expressible (M := M) (fun valuation => columns (valuation X) (valuation Y) (valuation Z) (valuation b) (valuation d) (valuation f) (valuation i)) :=
  (dall (dall (dall (dall (dimp (dbinary (.inl (.inl (.inl (.inr ()))))) (dimp (dscore (.inl (.inl (.inl (.inl X)))) (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dimp (dscore (.inl (.inl (.inl (.inl Y)))) (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dimp (dscore (.inl (.inl (.inl (.inl Z)))) (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dbalanced (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl b)))) (.inl (.inr ())) (.inl (.inl (.inl (.inl d)))) (.inr ()) (.inl (.inl (.inl (.inl f)))))))))))))




variable {h : M ⊨ zf}

theorem balanced_iff (a b c d e f : Num h) :
    balanced a.val b.val c.val d.val e.val f.val ↔
      (a * d + c * b) * f = e * (b * d) := by
  constructor
  · rintro ⟨p, q, s, t, u, hp, hq, hs, ht, hu, hu'⟩
    rw [zf_mul_unique h hp (Num.muls a d), zf_mul_unique h hq (Num.muls c b)] at hs
    rw [zf_add_unique h hs (Num.adds (a*d) (c*b))] at hu
    rw [zf_mul_unique h ht (Num.muls b d)] at hu'
    exact Num.ext ((zf_mul_unique h (Num.muls (a*d+c*b) f) hu).trans
      (zf_mul_unique h hu' (Num.muls e (b*d))))
  · intro he
    refine ⟨_, _, _, _, _, Num.muls a d, Num.muls c b, Num.adds _ _, Num.muls b d,
      Num.muls _ _, ?_⟩
    rw [he]
    exact Num.muls _ _

theorem mean_eq {a u v : Num h} (hs : ∃ t, add a.val a.val t ∧ add u.val v.val t) :
    a + a = u + v := by
  obtain ⟨t, ht, ht'⟩ := hs
  exact Num.ext ((zf_add_unique h (Num.adds a a) ht).trans (zf_add_unique h ht' (Num.adds u v)))

theorem balance_step {a b c d e f x x' y y' z z' : Num h}
    (ha : a + a = x + x') (hc : c + c = y + y') (he : e + e = z + z')
    (hl : (x * d + y * b) * f = z * (b * d))
    (hr : (x' * d + y' * b) * f = z' * (b * d)) :
    (a * d + c * b) * f = e * (b * d) := by
  have eq : (a*d+c*b)*f + (a*d+c*b)*f = e*(b*d) + e*(b*d) := by
    calc
      _ = ((a+a)*d + (c+c)*b)*f := by rw [← add_mul, add_mul a, add_mul c]; ac_rfl
      _ = ((x + x')*d + (y + y')*b)*f := by rw [ha, hc]
      _ = (x*d + y*b)*f + (x'*d + y'*b)*f := by
        rw [add_mul x, add_mul y, ← add_mul (x*d+y*b)]; ac_rfl
      _ = _ := by rw [hl, hr, ← add_mul z, ← he, add_mul e]
  exact le_antisymm (le_of_not_gt (fun ht => (ne_of_lt (add_lt_add ht ht)) eq.symm))
    (le_of_not_gt (fun ht => (ne_of_lt (add_lt_add ht ht)) eq))

theorem shade.hit {C r : M} {a b : Num h} (hs : shade C r a.val b.val) (hr : mem r C) :
    a = b := Num.ext (hs.elim And.right (fun he => (he.1 hr).elim))

theorem shade.miss {C r : M} {a b : Num h} (hs : shade C r a.val b.val) (hr : ¬mem r C) :
    a = 0 :=
  Num.ext (zf_zero_unique h (hs.elim (fun he => (hr he.1).elim) And.right) (Num.is_zero h))

theorem balance_flat {C D E r : M} {a b c d e f : Num h}
    (ha : shade C r a.val b.val) (hc : shade D r c.val d.val) (he : shade E r e.val f.val)
    (hdis : mem r C → ¬mem r D) (hu : mem r E ↔ mem r C ∨ mem r D) :
    (a*d+c*b)*f = e*(b*d) := by
  by_cases hx : mem r C
  · rw [ha.hit hx, hc.miss (hdis hx), he.hit (hu.mpr (.inl hx)), Num.z_mul, add_zero]
    ac_rfl
  by_cases hy : mem r D
  · rw [ha.miss hx, hc.hit hy, he.hit (hu.mpr (.inr hy)), Num.z_mul, _root_.zero_add]
    ac_rfl
  have hz : ¬mem r E := fun hz => ((hu.mp hz).elim hx hy)
  rw [ha.miss hx, hc.miss hy, he.miss hz, Num.z_mul, Num.z_mul, add_zero, Num.z_mul, Num.z_mul]



theorem node_exists {C X z i r : M} {b : Num h} (ht : tree C X b.val z)
    (hz : zero z) (hi : nat i) (hr : binary r) :
    ∃ a : Num h, node C X b.val i r a.val := by
  obtain ⟨a, ha⟩ := ht i r hi (Maximal.zero_le h hz hi) hr
  exact ⟨⟨a, ha.1.1⟩, ha⟩

theorem descend {C D E X Y Z i j o : M} {b d f : Num h}
    (ho : zero o) (hx : tree C X b.val o) (hy : tree D Y d.val o) (hz : tree E Z f.val o)
    (hi : nat i) (hj : succ i j) (hs : columns X Y Z b.val d.val f.val j) :
    columns X Y Z b.val d.val f.val i := by
  intro r A B H hr hA hB hH
  let a : Num h := ⟨A, hA.1⟩
  let c : Num h := ⟨B, hB.1⟩
  let e : Num h := ⟨H, hH.1⟩
  obtain ⟨l, t, hf⟩ := fork_exists h hi hr
  have hjn := hi.succ h hj
  obtain ⟨x, hxl⟩ := node_exists hx ho hjn hf.1
  obtain ⟨x', hxt⟩ := node_exists hx ho hjn hf.2.1
  obtain ⟨y, hyl⟩ := node_exists hy ho hjn hf.1
  obtain ⟨y', hyt⟩ := node_exists hy ho hjn hf.2.1
  obtain ⟨z, hzl⟩ := node_exists hz ho hjn hf.1
  obtain ⟨z', hzt⟩ := node_exists hz ho hjn hf.2.1
  have hle := Maximal.zero_le h ho hi
  have hma := (hx.get hi hle hr hA).2.2.2.2.2 _ _ _ _ _ hj hf hxl.1 hxt.1
  have hmc := (hy.get hi hle hr hB).2.2.2.2.2 _ _ _ _ _ hj hf hyl.1 hyt.1
  have hme := (hz.get hi hle hr hH).2.2.2.2.2 _ _ _ _ _ hj hf hzl.1 hzt.1
  have hl := (balanced_iff x b y d z f).mp (hs _ _ _ _ hf.1 hxl.1 hyl.1 hzl.1)
  have ht := (balanced_iff x' b y' d z' f).mp (hs _ _ _ _ hf.2.1 hxt.1 hyt.1 hzt.1)
  exact (balanced_iff a b c d e f).mpr (balance_step
    (mean_eq (a := a) hma) (mean_eq (a := c) hmc) (mean_eq (a := e) hme) hl ht)

theorem flat_at {C i n r : M} (hc : Batches.constantOn C i)
    (hs : sub i n) (hr : binary r) : flat C n r := by
  intro t ht ha
  have he := agrees_shorten ha hs
  exact ⟨fun hm => hc t r hm hr (agrees_symm he), fun hm => hc r t hm ht he⟩

theorem common_depth (h : M ⊨ zf) {C D E p q : M}
    (hp : banCode p C) (hq : banCode q D)
    (hu : ∀ r, mem r E ↔ mem r C ∨ mem r D) :
    ∃ n, nat n ∧ ∀ r, binary r → flat C n r ∧ flat D n r ∧ flat E n r := by
  obtain ⟨i, hi, hci⟩ := Batches.modulus h hp
  obtain ⟨j, hj, hdj⟩ := Batches.modulus h hq
  obtain ⟨n, hn, hin, hjn⟩ := DenseChoice.above h hi hj
  refine ⟨n, hn, fun r hr => ?_⟩
  have hx := flat_at hci (show sub i n from fun k => hn.transitive h i k hin) hr
  have hy := flat_at hdj (show sub j n from fun k => hn.transitive h j k hjn) hr
  exact ⟨hx, hy, fun t ht ha => (hu t).trans ((or_congr (hx t ht ha) (hy t ht ha)).trans
    (hu r).symm)⟩

theorem mass.root {C : M} {a b : Num h} (hm : mass C a.val b.val) :
    ∃ T, tree C T b.val (0 : Num h).val ∧ ∀ r, binary r → score T (0 : Num h).val r a.val := by
  obtain ⟨_, _, _, z, T, t, hz, ht, htree, hs⟩ := hm
  have ez := zf_zero_unique h hz (Num.is_zero h)
  subst z
  have hn := htree.get (0 : Num h).ok (.inr rfl) ht hs
  exact ⟨T, htree, fun r hr => hn.2.2.2.1 r hr (fun i hi => (hz i hi).elim)⟩

theorem mass.add_union {C D E : M} {a b c d e f : Num h}
    (hx : mass C a.val b.val) (hy : mass D c.val d.val) (hz : mass E e.val f.val)
    (hd : ∀ r, mem r C → ¬mem r D) (hu : ∀ r, mem r E ↔ mem r C ∨ mem r D) :
    (a*d+c*b)*f = e*(b*d) := by
  obtain ⟨X, hX, hA⟩ := hx.root
  obtain ⟨Y, hY, hB⟩ := hy.root
  obtain ⟨Z, hZ, hH⟩ := hz.root
  obtain ⟨p, hp⟩ := hx.2.2.1
  obtain ⟨q, hq⟩ := hy.2.2.1
  obtain ⟨n, hn, hflat⟩ := common_depth h hp hq hu
  have ho := Num.is_zero h
  have initial : columns X Y Z b.val d.val f.val n := by
    intro r A B H hr ha hc he
    let x : Num h := ⟨A, ha.1⟩
    let y : Num h := ⟨B, hc.1⟩
    let z : Num h := ⟨H, he.1⟩
    have hle := Maximal.zero_le h ho hn
    obtain ⟨hf, hg, hk⟩ := hflat r hr
    exact (balanced_iff x b y d z f).mpr (balance_flat
      ((hX.get hn hle hr ha).2.2.2.2.1 hf) ((hY.get hn hle hr hc).2.2.2.2.1 hg)
      ((hZ.get hn hle hr he).2.2.2.2.1 hk) (hd r) (hu r))
  have hdef : (Set.univ : Set M).Definable₁ L {i | ¬columns X Y Z b.val d.val f.val i} :=
    parameters (M := M) (n := 6) (k := 1)
      (dnot (dcolumns (α := Fin 6 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2)
        (.inl 3) (.inl 4) (.inl 5) (.inr 0))) ![X, Y, Z, b.val, d.val, f.val]
  have hzero : columns X Y Z b.val d.val f.val (0 : Num h).val :=
    backward h (P := {i | columns X Y Z b.val d.val f.val i}) hdef ho hn initial
      (fun _ _ hi hj => descend ho hX hY hZ hi hj)
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h ho
  exact (balanced_iff a b c d e f).mp (hzero r _ _ _ hr (hA r hr) (hB r hr) (hH r hr))

theorem mass.unique {C : M} {a b c d : Num h}
    (hx : mass C a.val b.val) (hy : mass C c.val d.val) : a*d = c*b := by
  obtain ⟨z, hz⟩ := zf_empty h
  have hu : ∀ r, mem r C ↔ mem r C ∨ mem r z :=
    fun r => ⟨Or.inl, fun he => he.elim id (fun hm => (hz r hm).elim)⟩
  have he := hx.add_union (mass_empty h hz) hy (fun r _ => hz r) hu
  rw [Num.z_mul, add_zero, mul_one, mul_one] at he
  exact he


end Fair
end IU822Internal

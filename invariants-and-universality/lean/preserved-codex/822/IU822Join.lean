import IU822Degree
import IU822Arithmetic

/-!
Every pair of binary reals has a unique internal interleaving. The parity
induction works for all naturals of the model. Separation for the read graph
takes place on the internal product of omega with the ordinal two.
-/

namespace IU822Internal
universe u
variable {M : Type u} [L.Structure M]

namespace JoinProof
open FirstOrder FirstOrder.Language Code

def position (i n : M) : Prop :=
  ∃ e, add n n e ∧ (e = i ∨ succ e i)

def readAt (c r i b : M) : Prop :=
  ∃ n e, add n n e ∧ ((e = i ∧ app c n b) ∨ (succ e i ∧ app r n b))

theorem dposition {α : Type} (i n : α) :
    Expressible (M := M) (fun v => position (v i) (v n)) :=
  dex (dand (dadd (.inl n) (.inl n) (.inr ()))
    (dor (deq (.inr ()) (.inl i)) (dsucc (.inr ()) (.inl i))))

theorem position_def :
    (Set.univ : Set M).Definable₁ L {i | ∃! n, position i n} := by
  have hd : Expressible (M := M) (fun v : Fin 0 ⊕ Fin 1 → M => ∃! n, position (v (.inr 0)) n) :=
    (duniq (dposition (.inl (Sum.inr 0 : Fin 0 ⊕ Fin 1)) (.inr ())))
  exact parameters (M := M) (n := 0) (k := 1) hd Fin.elim0

theorem dreadAt {α : Type} (c r i b : α) :
    Expressible (M := M) (fun v => readAt (v c) (v r) (v i) (v b)) :=
  dex (dex (dand (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ()))
    (dor (dand (deq (.inr ()) (.inl (.inl i)))
      (dapp (.inl (.inl c)) (.inl (.inr ())) (.inl (.inl b))))
     (dand (dsucc (.inr ()) (.inl (.inl i)))
      (dapp (.inl (.inl r)) (.inl (.inr ())) (.inl (.inl b)))))))

theorem read_def (c r : M) :
    (Set.univ : Set M).Definable₁ L
      {p | ∃ i b, orderedPair p i b ∧ readAt c r i b} := by
  have hd : Expressible (M := M) (fun v : Fin 2 ⊕ Fin 1 → M => ∃ i b, orderedPair (v (.inr 0)) i b ∧ readAt (v (.inl 0)) (v (.inl 1)) i b) :=
    (dex (dex (dand
      (dorderedPair (.inl (.inl (Sum.inr 0 : Fin 2 ⊕ Fin 1))) (.inl (.inr ())) (.inr ()))
      (dreadAt (.inl (.inl (.inl 0))) (.inl (.inl (.inl 1)))
        (.inl (.inr ())) (.inr ())))))
  exact parameters (M := M) (n := 2) (k := 1) hd ![c, r]

theorem succ_left_def (a b : M) :
    (Set.univ : Set M).Definable₁ L
      {i | ∀ u v, add a i u → add b i v → succ u v} := by
  have hd : Expressible (M := M) (fun v : Fin 2 ⊕ Fin 1 → M => ∀ u y, add (v (.inl 0)) (v (.inr 0)) u → add (v (.inl 1)) (v (.inr 0)) y → succ u y) :=
    (dall (dall (dimp
      (dadd (.inl (.inl (.inl 0))) (.inl (.inl (Sum.inr 0 : Fin 2 ⊕ Fin 1))) (.inl (.inr ())))
      (dimp (dadd (.inl (.inl (.inl 1))) (.inl (.inl (.inr 0))) (.inr ()))
        (dsucc (.inl (.inr ())) (.inr ()))))))
  exact parameters (M := M) (n := 2) (k := 1) hd ![a, b]

theorem zf_no_cycle (h : M ⊨ zf) {x y : M} (hxy : mem x y) (hyx : mem y x) : False := by
  obtain ⟨p, hp⟩ := zf_pairing h x y
  have hx := (hp x).mpr (Or.inl rfl)
  have hy := (hp y).mpr (Or.inr rfl)
  obtain ⟨a, ha, ha'⟩ := zf_foundation h p ⟨x, hx⟩
  rcases (hp a).mp ha with rfl | rfl
  · exact ha' _ hyx hy
  · exact ha' _ hxy hx

theorem succ_injective (h : M ⊨ zf) {x y z : M} (hx : succ x z) (hy : succ y z) :
    x = y := by
  rcases (hy x).mp ((hx x).mpr (Or.inr rfl)) with hxy | hxy
  · rcases (hx y).mp ((hy y).mpr (Or.inr rfl)) with hyx | hyx
    · exact (zf_no_cycle h hxy hyx).elim
    · exact hyx.symm
  · exact hxy

theorem dpred {α : Type} (i : α) :
    Expressible (M := M) (fun v => zero (v i) ∨ ∃ j, nat j ∧ succ j (v i)) :=
  dor (dzero i) (dex (dand (dnat (.inr ())) (dsucc (.inr ()) (.inl i))))

theorem zf_pred (h : M ⊨ zf) {i : M} (hi : nat i) :
    zero i ∨ ∃ j, nat j ∧ succ j i := by
  have hdef : (Set.univ : Set M).Definable₁ L {x | zero x ∨ ∃ j, nat j ∧ succ j x} :=
    parameters (M := M) (n := 0) (k := 1)
      (dpred (M := M) (Sum.inr 0 : Fin 0 ⊕ Fin 1)) Fin.elim0
  exact zf_induction h hdef (fun _ hz => Or.inl hz)
    (fun x _ hx _ hxy => Or.inr ⟨x, hx, hxy⟩) i hi

theorem add_nat {a b c : M} (h : add a b c) : nat a ∧ nat b ∧ nat c := by
  obtain ⟨w, _, _, _, hw, ha, hb, hc, _⟩ := h
  exact ⟨⟨w, hw, ha⟩, ⟨w, hw, hb⟩, ⟨w, hw, hc⟩⟩


theorem succ_left (h : M ⊨ zf) {a b i u v : M} (hs : succ a b)
    (hu : add a i u) (hv : add b i v) : succ u v := by
  have ha := (add_nat hu).1
  have hb := (add_nat hv).1
  have hi := (add_nat hu).2.1
  refine zf_induction h (succ_left_def a b) ?_ ?_ i hi u v hu hv
  · intro e he x y hx hy
    rw [zf_add_unique h hx (zf_add_zero h ha he), zf_add_unique h hy (zf_add_zero h hb he)]
    exact hs
  · intro j k hj ih hjk x y hx hy
    obtain ⟨l, hl⟩ := zf_add h ha hj
    obtain ⟨m, hm⟩ := zf_add h hb hj
    obtain ⟨n, hn⟩ := zf_succ h m
    have hlm := ih l m hl hm
    rw [zf_add_unique h hx (zf_add_succ h hl hjk hlm),
      zf_add_unique h hy (zf_add_succ h hm hjk hn)]
    exact hn

theorem dbl_step (h : M ⊨ zf) {i j e u v : M} (hi : add i i e)
    (hij : succ i j) (heu : succ e u) (huv : succ u v) : add j j v := by
  have hni := (add_nat hi).1
  obtain ⟨k, hk⟩ := zf_add h (nat.succ h hni hij) hni
  have heq := zf_succ_unique h (succ_left h hij hi hk) heu
  subst k
  exact zf_add_succ h hk hij huv

theorem dbl_pred (h : M ⊨ zf) {i e : M} (ha : add i i e) :
    (zero i ∧ e = i) ∨ ∃ j f u, succ j i ∧ add j j f ∧ succ f u ∧ succ u e := by
  have hi := (add_nat ha).1
  rcases zf_pred h hi with hz | ⟨j, hj, hji⟩
  · exact Or.inl ⟨hz, zf_add_unique h ha (zf_add_zero h hi hz)⟩
  · obtain ⟨f, hf⟩ := zf_add h hj hj
    obtain ⟨u, hu⟩ := zf_succ h f
    obtain ⟨v, hv⟩ := zf_succ h u
    have he := zf_add_unique h ha (dbl_step h hf hji hu hv)
    subst e
    exact Or.inr ⟨j, f, u, hji, hf, hu, hv⟩

theorem succ_position (h : M ⊨ zf) {i j m : M} (hij : succ i j)
    (hm : position j m) :
    ∃ n e, add n n e ∧ ((e = i ∧ n = m) ∨ (succ e i ∧ succ n m)) := by
  obtain ⟨e, ha, he | he⟩ := hm
  · subst e
    rcases dbl_pred h ha with ⟨hz, he⟩ | ⟨n, f, u, hnm, hf, hfu, huj⟩
    · subst m
      exact (hz i hij.self).elim
    · have hui := succ_injective h huj hij
      subst u
      exact ⟨n, f, hf, Or.inr ⟨hfu, hnm⟩⟩
  · exact ⟨m, e, ha, Or.inl ⟨succ_injective h he hij, rfl⟩⟩

theorem position_unique (h : M ⊨ zf) {i : M} (hi : nat i) :
    ∃! n, position i n := by
  refine zf_induction h position_def ?_ ?_ i hi
  · intro z hz
    refine ⟨z, ⟨z, zf_add_zero h (zero.nat h hz) hz, Or.inl rfl⟩, ?_⟩
    rintro m ⟨e, he, rfl | hes⟩
    · rcases dbl_pred h he with ⟨_, heq⟩ | ⟨_, _, u, _, _, _, hu⟩
      · exact heq.symm
      · exact (hz u hu.self).elim
    · exact (hz e hes.self).elim
  · intro k l _ ih hkl
    obtain ⟨n, ⟨e, he, hei⟩, hu⟩ := ih
    have next (m : M) (hm : position l m) :
        (e = k ∧ n = m) ∨ (succ e k ∧ succ n m) := by
      obtain ⟨a, b, ha, hab⟩ := succ_position h hkl hm
      have heq := hu a ⟨b, ha, hab.imp And.left And.left⟩
      subst a
      have hbe := zf_add_unique h ha he
      subst b
      exact hab
    rcases hei with rfl | hes
    · refine ⟨n, ⟨_, he, Or.inr hkl⟩, fun m hm => ?_⟩
      rcases next m hm with hh | hh
      · exact hh.2.symm
      · exact (zf_no_mem_self h _ hh.1.self).elim
    · obtain ⟨a, ha⟩ := zf_succ h n
      refine ⟨a, ⟨l, dbl_step h he ha hes hkl, Or.inl rfl⟩, fun m hm => ?_⟩
      rcases next m hm with ⟨heq, _⟩ | hh
      · subst k
        exact (zf_no_mem_self h _ hes.self).elim
      · exact zf_succ_unique h hh.2 ha


theorem even_read (h : M ⊨ zf) {n e : M} (ha : add n n e) (c r b : M) :
    readAt c r e b ↔ app c n b := by
  refine ⟨?_, fun hb => ⟨n, e, ha, Or.inl ⟨rfl, hb⟩⟩⟩
  rintro ⟨m, f, hm, hb⟩
  have hmn : m = n := (position_unique h (add_nat ha).2.2).unique
    ⟨f, hm, hb.imp And.left And.left⟩ ⟨e, ha, Or.inl rfl⟩
  subst m
  have hfe := zf_add_unique h hm ha
  subst f
  rcases hb with hcb | hcb
  · exact hcb.2
  · exact (zf_no_mem_self h _ hcb.1.self).elim

theorem odd_read (h : M ⊨ zf) {n e o : M} (ha : add n n e) (hs : succ e o)
    (c r b : M) : readAt c r o b ↔ app r n b := by
  refine ⟨?_, fun hb => ⟨n, e, ha, Or.inr ⟨hs, hb⟩⟩⟩
  rintro ⟨m, f, hm, hb⟩
  have hmn : m = n := (position_unique h (nat.succ h (add_nat ha).2.2 hs)).unique
    ⟨f, hm, hb.imp And.left And.left⟩ ⟨e, ha, Or.inr hs⟩
  subst m
  have hfe := zf_add_unique h hm ha
  subst f
  rcases hb with ⟨rfl, _⟩ | hcb
  · exact (zf_no_mem_self h _ hs.self).elim
  · exact hcb.2

theorem read_typed (h : M ⊨ zf) {c r i b : M} (hc : binary c) (hr : binary r)
    (hb : readAt c r i b) : nat i ∧ bit b := by
  obtain ⟨n, e, he, ⟨rfl, ha⟩ | ⟨hs, ha⟩⟩ := hb
  · obtain ⟨_, _, _, ht, hg⟩ := hc
    exact ⟨(add_nat he).2.2, (ht b).mp (app_typed hg ha).2⟩
  · obtain ⟨_, _, _, ht, hg⟩ := hr
    exact ⟨nat.succ h (add_nat he).2.2 hs, (ht b).mp (app_typed hg ha).2⟩

theorem read_total (h : M ⊨ zf) {c r i : M} (hc : binary c) (hr : binary r)
    (hi : nat i) : ∃! b, readAt c r i b := by
  obtain ⟨n, ⟨e, he, hei⟩, _⟩ := position_unique h hi
  rcases hei with rfl | hs
  · obtain ⟨_, _, hw, _, hg⟩ := hc
    exact (existsUnique_congr (even_read h he c r)).mpr
      (hg.2 n ((hw.mem_iff n).mpr (add_nat he).1))
  · obtain ⟨_, _, hw, _, hg⟩ := hr
    exact (existsUnique_congr (odd_read h he hs c r)).mpr
      (hg.2 n ((hw.mem_iff n).mpr (add_nat he).1))

theorem join_graph (h : M ⊨ zf) {c r : M} (hc : binary c) (hr : binary r) :
    ∃ j, binary j ∧ ∀ i b, app j i b ↔ readAt c r i b := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨t, ht⟩ := zf_isTwo h
  obtain ⟨C, hC⟩ := zf_productBound h w t
  obtain ⟨j, hj⟩ := zf_separation h C (read_def c r)
  have hj' (i b : M) : app j i b ↔ readAt c r i b := by
    constructor
    · rintro ⟨p, hp, hmem⟩
      obtain ⟨_, u, v, hp', hrd⟩ := (hj p).mp hmem
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hp'
      exact hrd
    · intro hrd
      obtain ⟨p, hp⟩ := zf_orderedPair h i b
      obtain ⟨hi, hb⟩ := read_typed h hc hr hrd
      have hpc := hC p i b ((hw.mem_iff _).mpr hi) ((ht _).mpr hb) hp
      exact ⟨p, hp, (hj p).mpr ⟨hpc, i, b, hp, hrd⟩⟩
  refine ⟨j, ⟨w, t, hw, ht, ?_, ?_⟩, hj'⟩
  · intro p hp
    obtain ⟨_, i, b, hip, hrd⟩ := (hj p).mp hp
    obtain ⟨hi, hb⟩ := read_typed h hc hr hrd
    exact ⟨i, b, (hw.mem_iff _).mpr hi, (ht _).mpr hb, hip⟩
  · intro i hi
    exact (existsUnique_congr (hj' i)).mpr (read_total h hc hr ((hw.mem_iff i).mp hi))

end JoinProof
open JoinProof

theorem zf_interleave (h : M ⊨ zf) {c r : M} (hc : binary c) (hr : binary r) :
    ∃ j, interleave j c r := by
  obtain ⟨j, hj, hj'⟩ := join_graph h hc hr
  refine ⟨j, hj, hc, hr, ?_⟩
  intro n hn
  obtain ⟨e, he⟩ := zf_add h hn hn
  obtain ⟨o, ho⟩ := zf_succ h e
  exact ⟨e, o, he, ho, fun b =>
    ⟨(hj' e b).trans (even_read h he c r b), (hj' o b).trans (odd_read h he ho c r b)⟩⟩


open FirstOrder FirstOrder.Language

theorem interleave.read (h : M ⊨ zf) {j c r : M} (hj : interleave j c r)
    {i : M} (hi : nat i) (b : M) : app j i b ↔ readAt c r i b := by
  obtain ⟨n, ⟨e, he, hs⟩, _⟩ := position_unique h hi
  obtain ⟨u, v, hu, hv, hr⟩ := hj.2.2.2 n (add_nat he).1
  have hue := zf_add_unique h hu he
  subst u
  rcases hs with rfl | hs
  · exact (hr b).1.trans (even_read h he c r b).symm
  · have hvi := zf_succ_unique h hv hs
    subst v
    exact (hr b).2.trans (odd_read h he hs c r b).symm

theorem interleave.subset (h : M ⊨ zf) {j k c r : M} (hj : interleave j c r)
    (hk : interleave k c r) : sub j k := by
  intro p hp
  obtain ⟨w, _, hw, _, hg⟩ := hj.1
  obtain ⟨i, b, hiw, _, hip⟩ := hg.1 p hp
  have hi := (hw.mem_iff i).mp hiw
  have hread := (hj.read h hi b).mp ⟨p, hip, hp⟩
  obtain ⟨q, hq, hqk⟩ := (hk.read h hi b).mpr hread
  exact zf_orderedPair_unique h hq hip ▸ hqk

theorem interleave.unique (h : M ⊨ zf) {j k c r : M} (hj : interleave j c r)
    (hk : interleave k c r) : j = k :=
  zf_extensionality h j k (fun p => ⟨hj.subset h hk p, hk.subset h hj p⟩)

theorem zf_interleave_unique (h : M ⊨ zf) {c r : M} (hc : binary c) (hr : binary r) :
    ∃! j, interleave j c r := by
  obtain ⟨j, hj⟩ := zf_interleave h hc hr
  exact ⟨j, hj, fun _ hk => hk.unique h hj⟩

theorem interleave.above_iff (h : M ⊨ zf) {j c r : M} (hj : interleave j c r)
    (d : M) : aboveJoin d c r ↔ above d j := by
  refine ⟨?_, fun hd => ⟨j, hj, hd⟩⟩
  rintro ⟨k, hk, hd⟩
  exact hk.unique h hj ▸ hd

theorem interleave.above_iff_all (h : M ⊨ zf) {j c r d : M} (hj : interleave j c r)
    (hd : degree d) : aboveJoin d c r ↔ ∀ x, mem x d → turingLe j x :=
  (hj.above_iff h d).trans (hd.above_iff_all j)

end IU822Internal

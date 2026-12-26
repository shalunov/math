import IU822Join
import IU822Decode
import IU822Play

/-!
Countable selection of internal binary codes for the diagonal game.
Player I names the requested row with the opening move. Player II must
write a code in that row on the odd moves. A single winning strategy for
II determines a unique code at each constant play by I. Replacement
collects the pairs in the model, including at nonstandard row indices.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code JoinProof DiagProb
universe u
variable {M : Type u} [L.Structure M]

namespace CodeChoice

theorem replaceGraph (h : M ⊨ zf) (D C : M) (R : M → M → Prop)
    (hd : (Set.univ : Set M).Definable₂ L {p | ∃ y, orderedPair p.2 p.1 y ∧ R p.1 y})
    (hf : ∀ x, mem x D → ∃! y, R x y)
    (hc : ∀ x y, mem x D → R x y → mem y C) :
    ∃ F, graph F D C ∧ ∀ x y, mem x D → (app F x y ↔ R x y) := by
  obtain ⟨F, hF⟩ := zf_replacement h D hd (by
    intro x hx
    obtain ⟨y, hy, hu⟩ := hf x hx
    obtain ⟨p, hp⟩ := zf_orderedPair h x y
    refine ⟨p, ⟨y, hp, hy⟩, ?_⟩
    rintro q ⟨z, hq, hz⟩
    have e := hu z hz
    subst z
    exact zf_orderedPair_unique h hq hp)
  have he : ∀ x y, mem x D → (app F x y ↔ R x y) := by
    intro x y hx
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨u, _, v, hq, hv⟩ := (hF p).mp hm
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hq
      exact hv
    · intro hy
      obtain ⟨p, hp⟩ := zf_orderedPair h x y
      exact ⟨p, hp, (hF p).mpr ⟨x, hx, y, hp, hy⟩⟩
  refine ⟨F, ⟨?_, fun x hx => (existsUnique_congr (fun y => he x y hx)).mpr (hf x hx)⟩, he⟩
  intro p hp
  obtain ⟨x, hx, y, hxy, hy⟩ := (hF p).mp hp
  exact ⟨x, y, hx, hc x y hx hy, hxy⟩

theorem histories (h : M ⊨ zf) : ∃ D : M, ∀ p, mem p D ↔ ∃ i, history p i := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨U, hU⟩ := zf_productBound h w w
  obtain ⟨V, hV⟩ := zf_power h U
  have hd : (Set.univ : Set M).Definable₁ L {p | ∃ i, history p i} :=
    parameters (M := M) (n := 0) (k := 1)
      (dex (dhistory (α := (Fin 0 ⊕ Fin 1) ⊕ Unit) (.inl (.inr 0)) (.inr ()))) Fin.elim0
  obtain ⟨D, hD⟩ := zf_separation h V hd
  refine ⟨D, fun p => (hD p).trans ⟨And.right, fun hp => ⟨?_, hp⟩⟩⟩
  obtain ⟨i, u, hu, hi, hg⟩ := hp
  have eq := zf_omega_unique h hu hw
  subst u
  refine (hV p).mpr ?_
  intro q hq
  obtain ⟨k, b, hk, hb, hpq⟩ := hg.1 q hq
  exact hU q k b ((hw.mem_iff _).mpr (((hw.mem_iff _).mp hi).mem_nat h k hk)) hb hpq

theorem length_unique (h : M ⊨ zf) {p i j : M} (hi : history p i)
    (hj : history p j) : i = j := by
  obtain ⟨_, _, _, gi⟩ := hi
  obtain ⟨_, _, _, gj⟩ := hj
  refine zf_extensionality h i j (fun k => ⟨?_, ?_⟩)
  · intro hk
    obtain ⟨_, hb, _⟩ := gi.2 k hk
    exact (app_typed gj hb).1
  · intro hk
    obtain ⟨_, hb, _⟩ := gj.2 k hk
    exact (app_typed gi hb).1

def tapeMove (x p b : M) : Prop :=
  ∃ i k, history p i ∧ position i k ∧ app x k b

theorem dtapeMove {α : Type} (x p b : α) :
    Expressible (M := M) (fun v => tapeMove (v x) (v p) (v b)) :=
  dex (dex (dand (dhistory (.inl (.inl p)) (.inl (.inr ())))
    (dand (dposition (.inl (.inr ())) (.inr ()))
      (dapp (.inl (.inl x)) (.inr ()) (.inl (.inl b))))))

theorem tapeMove_iff (h : M ⊨ zf) {p i k : M} (hp : history p i)
    (hk : position i k) (x b : M) : tapeMove x p b ↔ app x k b := by
  refine ⟨?_, fun hb => ⟨i, k, hp, hk, hb⟩⟩
  rintro ⟨j, l, hj, hl, hb⟩
  have e := length_unique h hj hp
  subst j
  obtain ⟨w, hw, hi, _⟩ := hp
  exact (position_unique h ⟨w, hw, hi⟩).unique hl hk ▸ hb

theorem eq_move {z y i k b : M} (hz : baire z) (hy : baire y)
    (ha : app z i b) (hb : app y k b) (a : M) : app z i a ↔ app y k a := by
  obtain ⟨_, _, gz⟩ := hz
  obtain ⟨_, _, gy⟩ := hy
  exact ⟨fun hv => app_unique gz ha hv ▸ hb, fun hv => app_unique gy hb hv ▸ ha⟩

end CodeChoice
open CodeChoice

def tapeStrategy (t x : M) : Prop :=
  strategy t ∧ ∀ p i k, history p i → position i k → ∀ b, app t p b ↔ app x k b

theorem zf_tapeStrategy (h : M ⊨ zf) {x : M} (hx : baire x) :
    ∃ t, tapeStrategy t x := by
  obtain ⟨w, hw, gx⟩ := hx
  obtain ⟨D, hD⟩ := histories h
  have hd : (Set.univ : Set M).Definable₂ L
      {a | ∃ b, orderedPair a.2 a.1 b ∧ tapeMove x a.1 b} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (dtapeMove (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![x]
  have ht : ∀ p, mem p D → ∃! b, tapeMove x p b := by
    intro p hp
    obtain ⟨i, hi⟩ := (hD p).mp hp
    have hni : nat i := by
      obtain ⟨u, hu, hiu, _⟩ := hi
      exact ⟨u, hu, hiu⟩
    obtain ⟨k, hk, _⟩ := position_unique h hni
    have hnk : nat k := by
      obtain ⟨_, ha, _⟩ := hk
      exact (add_nat ha).1
    exact (existsUnique_congr (tapeMove_iff h hi hk x)).mpr
      (gx.2 k ((hw.mem_iff k).mpr hnk))
  obtain ⟨t, gt, et⟩ := replaceGraph h D w (tapeMove x) hd ht (by
    rintro _ _ _ ⟨_, _, _, _, hb⟩
    exact (app_typed gx hb).2)
  exact ⟨t, ⟨w, D, hw, hD, gt⟩, fun p i _ hp hk b =>
    (et p b ((hD p).mpr ⟨i, hp⟩)).trans (tapeMove_iff h hp hk x b)⟩

def readsI (z x : M) : Prop :=
  ∀ k, nat k → ∃ i, add k k i ∧ ∀ b, app z i b ↔ app x k b

def readsII (z x : M) : Prop :=
  ∀ k, nat k → ∃ i j, add k k i ∧ succ i j ∧ ∀ b, app z j b ↔ app x k b

theorem tapeStrategy.readI {z t x : M} (ht : tapeStrategy t x)
    (hz : baire z) (hx : baire x) (hf : followsI z t) : readsI z x := by
  intro k hk
  obtain ⟨i, p, b, hi, hp, hb, ha⟩ := hf k hk
  exact ⟨i, hi, eq_move hz hx ha ((ht.2 p i k hp.1 ⟨i, hi, .inl rfl⟩ b).mp hb)⟩

theorem tapeStrategy.readII {z t x : M} (ht : tapeStrategy t x)
    (hz : baire z) (hx : baire x) (hf : followsII z t) : readsII z x := by
  intro k hk
  obtain ⟨i, j, p, b, hi, hj, hp, hb, ha⟩ := hf k hk
  exact ⟨i, j, hi, hj, eq_move hz hx ha ((ht.2 p j k hp.1 ⟨i, hi, .inr hj⟩ b).mp hb)⟩

theorem zf_playAgainstI (h : M ⊨ zf) {s x : M} (hs : strategy s) (hx : baire x) :
    ∃ z, baire z ∧ followsI z s ∧ readsII z x := by
  obtain ⟨t, ht⟩ := zf_tapeStrategy h hx
  obtain ⟨z, hz, hi, hii⟩ := zf_play h hs ht.1
  exact ⟨z, hz, hi, ht.readII hz hx hii⟩

theorem zf_playAgainstII (h : M ⊨ zf) {s x : M} (hs : strategy s) (hx : baire x) :
    ∃ z, baire z ∧ followsII z s ∧ readsI z x := by
  obtain ⟨t, ht⟩ := zf_tapeStrategy h hx
  obtain ⟨z, hz, hi, hii⟩ := zf_play h ht.1 hs
  exact ⟨z, hz, hii, ht.readI hz hx hi⟩

namespace CodeChoice

def complete (R z : M) : Prop :=
  ∃ o n x, zero o ∧ app z o n ∧ binary x ∧ app R n x ∧ readsII z x

def constantI (z n : M) : Prop :=
  ∀ k, nat k → ∃ e, add k k e ∧ app z e n

def selected (R s n x : M) : Prop :=
  binary x ∧ app R n x ∧ ∃ z, baire z ∧ followsII z s ∧ constantI z n ∧ readsII z x

variable {α : Type}

theorem dsameMove (z x j k : α) :
    Expressible (M := M) (fun v => ∀ b, app (v z) (v j) b ↔ app (v x) (v k) b) :=
  dall (diff (dapp (.inl z) (.inl j) (.inr ())) (dapp (.inl x) (.inl k) (.inr ())))

theorem dreadsII (z x : α) :
    Expressible (M := M) (fun v => readsII (v z) (v x)) :=
  dall (dimp (dnat (.inr ())) (dex (dex (dand
    (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ())))
    (dand (dsucc (.inl (.inr ())) (.inr ()))
      (dsameMove (.inl (.inl (.inl z))) (.inl (.inl (.inl x))) (.inr ())
        (.inl (.inl (.inr ())))))))))

theorem dcomplete (R z : α) :
    Expressible (M := M) (fun v => complete (v R) (v z)) :=
  dex (dex (dex (dand (dzero (.inl (.inl (.inr ()))))
    (dand (dapp (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inl (.inr ())))
      (dand (dbinary (.inr ()))
        (dand (dapp (.inl (.inl (.inl R))) (.inl (.inr ())) (.inr ()))
          (dreadsII (.inl (.inl (.inl z))) (.inr ()))))))))

theorem dconstantI (z n : α) :
    Expressible (M := M) (fun v => constantI (v z) (v n)) :=
  dall (dimp (dnat (.inr ())) (dex (dand
    (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ()))
    (dapp (.inl (.inl z)) (.inr ()) (.inl (.inl n))))))

theorem dselected (R s n x : α) :
    Expressible (M := M) (fun v => selected (v R) (v s) (v n) (v x)) :=
  dand (dbinary x) (dand (dapp R n x)
    (dex (dand (dbaire (.inr ())) (dand (dfollowsII (.inr ()) (.inl s))
      (dand (dconstantI (.inr ()) (.inl n)) (dreadsII (.inr ()) (.inl x)))))))

theorem payoff (h : M ⊨ zf) (R : M) :
    ∃ P, ∀ z, mem z P ↔ baire z ∧ ¬ complete R z := by
  obtain ⟨B, hB⟩ := zf_baireCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {z | ¬ complete R z} :=
    parameters (M := M) (n := 1) (k := 1)
      (dnot (dcomplete (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0))) ![R]
  obtain ⟨P, hp⟩ := zf_separation h B hd
  exact ⟨P, fun z => (hp z).trans (and_congr (hB z) Iff.rfl)⟩

theorem constantBaire (h : M ⊨ zf) {n : M} (hn : nat n) :
    ∃ x, baire x ∧ ∀ k, nat k → app x k n := by
  obtain ⟨w, hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₂ L
      {a | ∃ b, orderedPair a.2 a.1 b ∧ b = n} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (deq (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (.inr ()) (.inl (.inl 0))))) ![n]
  obtain ⟨x, gx, hx⟩ := replaceGraph h w w (fun _ b => b = n) hd
    (fun _ _ => ⟨n, rfl, fun _ hb => hb⟩)
    (fun _ _ _ he => he.symm ▸ (hw.mem_iff n).mpr hn)
  exact ⟨x, ⟨w, hw, gx⟩, fun k hk => (hx k n ((hw.mem_iff k).mpr hk)).mpr rfl⟩

theorem opening (h : M ⊨ zf) {s o : M} (hs : strategy s) (ho : zero o) :
    ∃ n, nat n ∧ ∀ z, followsI z s → app z o n := by
  obtain ⟨w, hw⟩ := zf_omega h
  have hh : history o o := ⟨w, hw, hw.1.mem_zero h ho,
    fun p hp => (ho p hp).elim, fun i hi => (ho i hi).elim⟩
  obtain ⟨n, hn, hu⟩ := hs.eval hh
  refine ⟨n, hs.output hn, fun z hz => ?_⟩
  obtain ⟨i, p, b, hi, hp, hb, ha⟩ := hz o (ho.nat h)
  have ei := zf_add_unique h hi (zf_add_zero h (ho.nat h) ho)
  subst i
  obtain ⟨_, _, _, gp⟩ := hp.1
  have he : zero p := by
    intro q hq
    obtain ⟨a, _, hy, _⟩ := gp.1 q hq
    exact ho a hy
  have ep := zf_zero_unique h he ho
  subst p
  exact hu b hb ▸ ha

theorem winningII (h : M ⊨ zf) (had : internalAD M) {R : M}
    (ht : ∀ n, nat n → ∃ x, binary x ∧ app R n x) :
    ∃ s, strategy s ∧ ∀ z, baire z → followsII z s → complete R z := by
  obtain ⟨P, hP⟩ := payoff h R
  obtain ⟨s, hs, hi | hii⟩ := had P (fun z hz => ((hP z).mp hz).1)
  · obtain ⟨o, ho⟩ := zf_empty h
    obtain ⟨n, hn, hopen⟩ := opening h hs ho
    obtain ⟨x, hx, hr⟩ := ht n hn
    obtain ⟨z, hz, hf, hread⟩ := zf_playAgainstI h hs (hx.baire h)
    exact (((hP z).mp (hi z hz hf)).2 ⟨o, n, x, ho, hopen z hf, hx, hr, hread⟩).elim
  · exact ⟨s, hs, fun z hz hf => Classical.byContradiction fun hno =>
      hii z hz hf ((hP z).mpr ⟨hz, hno⟩)⟩

theorem select_exists (h : M ⊨ zf) {R s n : M}
    (hs : strategy s) (hwin : ∀ z, baire z → followsII z s → complete R z)
    (hn : nat n) : ∃ x, selected R s n x := by
  obtain ⟨c, hc, hconst⟩ := constantBaire h hn
  obtain ⟨z, hz, hf, hread⟩ := zf_playAgainstII h hs hc
  have he : constantI z n := by
    intro k hk
    obtain ⟨i, hi, he⟩ := hread k hk
    exact ⟨i, hi, (he n).mpr (hconst k hk)⟩
  obtain ⟨o, a, x, ho, ha, hx, hr, hodd⟩ := hwin z hz hf
  obtain ⟨i, hi, hn'⟩ := he o (ho.nat h)
  have ei := zf_add_unique h hi (zf_add_zero h (ho.nat h) ho)
  subst i
  have ea : a = n := by
    obtain ⟨_, _, gz⟩ := hz
    exact app_unique gz ha hn'
  subst a
  exact ⟨x, hx, hr, z, hz, hf, he, hodd⟩

theorem prefix_eq (h : M ⊨ zf) {z y p q i : M} (ha : agrees z y i)
    (hp : prefixOf z p i) (hq : prefixOf y q i) : p = q := by
  obtain ⟨_, _, _, gp⟩ := hp.1
  obtain ⟨_, _, _, gq⟩ := hq.1
  refine graph.ext h gp gq fun k b => ?_
  have same (hk : mem k i) : app p k b ↔ app q k b :=
    (hp.2 k hk b).trans ((ha k hk b).trans (hq.2 k hk b).symm)
  exact ⟨fun hb => (same (app_typed gp hb).1).mp hb,
    fun hb => (same (app_typed gq hb).1).mpr hb⟩

/- The two candidate plays agree through every internal length. The induction
predicate is the realization of agrees with the plays themselves as parameters. -/
theorem plays_agree (h : M ⊨ zf) {s n z y : M} (hs : strategy s)
    (hz : baire z) (fz : followsII z s) (cz : constantI z n)
    (hy : baire y) (fy : followsII y s) (cy : constantI y n) :
    ∀ i, nat i → agrees z y i := by
  have hd : (Set.univ : Set M).Definable₁ L {i | agrees z y i} :=
    parameters (M := M) (n := 2) (k := 1)
      (dagrees (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![z, y]
  refine zf_induction h hd (fun o ho i hi => (ho i hi).elim) ?_
  intro i j hi ih hij k hk
  have hind : agrees z y i := ih
  rcases (hij k).mp hk with hki | rfl
  · exact hind k hki
  obtain ⟨u, ⟨e, he, heq | hsucc⟩, _⟩ := position_unique h hi
  · obtain ⟨a, ha, hza⟩ := cz u (add_nat he).1
    obtain ⟨b, hb, hyb⟩ := cy u (add_nat he).1
    have ea := (zf_add_unique h ha he).trans heq
    have eb := (zf_add_unique h hb he).trans heq
    subst a b
    exact eq_move hz hy hza hyb
  · obtain ⟨a, b, p, c, ha, hb, hp, hc, hzc⟩ := fz u (add_nat he).1
    obtain ⟨a', b', q, d, ha', hb', hq, hd', hyd⟩ := fy u (add_nat he).1
    have ea := zf_add_unique h ha he
    have ea' := zf_add_unique h ha' he
    subst a a'
    have eb := zf_succ_unique h hb hsucc
    have eb' := zf_succ_unique h hb' hsucc
    subst b b'
    have eqp := prefix_eq h hind hp hq
    subst q
    have eqc := (hs.eval hp.1).unique hc hd'
    subst d
    exact eq_move hz hy hzc hyd

theorem select_unique (h : M ⊨ zf) {R s n x y : M} (hs : strategy s)
    (hx : selected R s n x) (hy : selected R s n y) : x = y := by
  obtain ⟨⟨_, _, hw, _, gx⟩, _, z, hz, fz, cz, rx⟩ := hx
  obtain ⟨⟨_, _, hw', _, gy⟩, _, v, hv, fv, cv, ry⟩ := hy
  have ha := plays_agree h hs hz fz cz hv fv cv
  refine graph.ext h gx gy (fun i b => ?_)
  have same (hi : nat i) : app x i b ↔ app y i b := by
    obtain ⟨e, j, he, hj, hjx⟩ := rx i hi
    obtain ⟨e', j', he', hj', hjy⟩ := ry i hi
    have ee := zf_add_unique h he' he
    subst e'
    have ej := zf_succ_unique h hj' hj
    subst j'
    obtain ⟨m, hm⟩ := zf_succ h j
    have hnm := nat.succ h (nat.succ h (add_nat he).2.2 hj) hm
    exact (hjx b).symm.trans ((ha m hnm j hm.self b).trans (hjy b))
  exact ⟨fun hb => (same ((hw.mem_iff i).mp (app_typed gx hb).1)).mp hb,
    fun hb => (same ((hw'.mem_iff i).mp (app_typed gy hb).1)).mpr hb⟩

end CodeChoice

/-- One internal sequence of binary codes for the prescribed family of
nonempty rows. The values are obtained by playing the same II strategy
for all internal requests and replacing each index by its coded pair. -/
theorem ad_realChoice (h : M ⊨ zf) (had : internalAD M) {R : M}
    (ht : ∀ n, nat n → ∃ x, binary x ∧ app R n x) :
    ∃ F w C : M, omega w ∧ (∀ x, mem x C ↔ binary x) ∧ graph F w C ∧
      ∀ n x, app F n x → app R n x := by
  obtain ⟨s, hs, hwin⟩ := winningII h had ht
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₂ L
      {a | ∃ x, orderedPair a.2 a.1 x ∧ selected R s a.1 x} :=
    parameters (M := M) (n := 2) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 2 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (dselected (α := (Fin 2 ⊕ Fin 2) ⊕ Unit)
          (.inl (.inl 0)) (.inl (.inl 1)) (.inl (.inr 0)) (.inr ())))) ![R, s]
  have hf : ∀ n, mem n w → ∃! x, selected R s n x := by
    intro n hn
    obtain ⟨x, hx⟩ := select_exists h hs hwin ((hw.mem_iff n).mp hn)
    exact ⟨x, hx, fun _ hy => select_unique h hs hy hx⟩
  obtain ⟨F, hg, he⟩ := replaceGraph h w C (selected R s) hd hf
    (fun _ x _ hx => (hC x).mpr hx.1)
  exact ⟨F, w, C, hw, hC, hg, fun n x ha =>
    ((he n x (app_typed hg ha).1).mp ha).2.1⟩

end IU822Internal

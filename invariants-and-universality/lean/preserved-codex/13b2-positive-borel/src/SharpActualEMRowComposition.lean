import SharpActualEMWordFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Internalize all pointwise actual assignment witnesses into a single
word-to-assignment map.  Only the tagged reads, which are expressible
by the membership language, are used in internal Choice. -/
theorem sharp_actual_em_collect_assignments {U E B Fixed H Words : V.obj}
    (stock : ∀ a, V.mem a E ↔ V.Map a V.omega U)
    (hm : V.Map H B U)
    (point : ∀ w, V.mem w Words → ∃ a, V.Map a V.omega U ∧
      (∀ n i, V.mem n V.omega → V.mem i B → V.atPair w n (V.ordered V.empty i) →
        V.app a n = V.app H i) ∧
      ∀ n x, V.mem n V.omega → V.mem x Fixed →
        V.atPair w n (V.ordered (V.succ V.empty) x) → V.app a n = x) :
    ∃ α, V.Map α Words E ∧
      (∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
        V.atPair w n (V.ordered V.empty i) → V.app (V.app α w) n = V.app H i) ∧
      ∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
        V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app α w) n = x := by
  obtain ⟨L,lr⟩ := V.relate Words E
    (push V.omega (push B (push Fixed (push H (push V.empty (V.env (V.succ V.empty)))))))
    (fun s =>
      (∀ n i q y, V.mem n (s 2) → V.mem i (s 3) → q = V.ordered (s 6) i →
        V.atPair (s 0) n q → V.atPair (s 5) i y → V.atPair (s 1) n y) ∧
      ∀ n x q, V.mem n (s 2) → V.mem x (s 4) → q = V.ordered (s 7) x →
        V.atPair (s 0) n q → V.atPair (s 1) n x) (by int16410)
  change V.Rel Words E L (fun w a =>
    (∀ n i q y, V.mem n V.omega → V.mem i B → q = V.ordered V.empty i →
      V.atPair w n q → V.atPair H i y → V.atPair a n y) ∧
    ∀ n x q, V.mem n V.omega → V.mem x Fixed → q = V.ordered (V.succ V.empty) x →
      V.atPair w n q → V.atPair a n x) at lr
  obtain ⟨α,am,ar⟩ := select lr (fun w ww => by
    obtain ⟨a,ma,mov,fix⟩ := point w ww
    refine ⟨a,(stock _).mpr ma,?_,?_⟩
    · rintro n i _ y nn ib rfl wi iy
      have e := (mov _ _ nn ib wi).trans (map_at hm iy)
      exact e ▸ (ma.2 _ nn).2
    · rintro n x _ nn xf rfl wx
      exact (fix _ _ nn xf wx) ▸ (ma.2 _ nn).2)
  refine ⟨α,am,?_,?_⟩
  · intro w n i ww nn ib wi
    exact map_at ((stock _).mp (am.2 _ ww).1) ((ar _ ww).1 _ _ _ _ nn ib rfl wi (hm.2 _ ib).2)
  · intro w n x ww nn xf wx
    exact map_at ((stock _).mp (am.2 _ ww).1) ((ar _ ww).2 _ _ _ nn xf rfl wx)

/-- Pull a partial selector back along the row map on the internally
coded product.  This preserves the exact domain and reflects all output
edges.  In particular no fallback value is assigned on undefined rows. -/
theorem sharp_actual_em_compose_rows {U Codes E α Words Terms D F : V.obj}
    (terms : V.Product Codes Words Terms) (am : V.Map α Words E) (fm : V.Map F D U) :
    ∃ L W, V.Map W L U ∧ V.sub L Terms ∧
      (∀ c w, V.mem c Codes → V.mem w Words →
        (V.mem (V.ordered c w) L ↔ V.mem (V.ordered c (V.app α w)) D)) ∧
      ∀ c w x, V.mem c Codes → V.mem w Words →
        (V.atPair W (V.ordered c w) x ↔ V.atPair F (V.ordered c (V.app α w)) x) := by
  obtain ⟨L,ld⟩ := V.cut Terms (push α (V.env D))
    (fun s => ∃ c w a i, s 0 = V.ordered c w ∧ V.atPair (s 1) w a ∧
      i = V.ordered c a ∧ V.mem i (s 2)) (by int16410)
  change ∀ t, V.mem t L ↔ V.mem t Terms ∧ ∃ c w a i, t = V.ordered c w ∧
    V.atPair α w a ∧ i = V.ordered c a ∧ V.mem i D at ld
  have field (c w : V.obj) (cc : V.mem c Codes) (ww : V.mem w Words) :
      V.mem (V.ordered c w) L ↔ V.mem (V.ordered c (V.app α w)) D := by
    constructor
    · intro h
      obtain ⟨_,d,v,a,_,e,va,rfl,da⟩ := (ld _).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact (map_at am va).symm ▸ da
    · intro h
      exact (ld _).mpr ⟨(terms _).mpr ⟨c,w,cc,ww,rfl⟩,c,w,_,_,rfl,(am.2 _ ww).2,rfl,h⟩
  obtain ⟨J,jr⟩ := V.relate L U (push α (V.env F))
    (fun s => ∃ c w a i, s 0 = V.ordered c w ∧ V.atPair (s 2) w a ∧
      i = V.ordered c a ∧ V.atPair (s 3) i (s 1)) (by int16410)
  change V.Rel L U J (fun t x => ∃ c w a i, t = V.ordered c w ∧
    V.atPair α w a ∧ i = V.ordered c a ∧ V.atPair F i x) at jr
  obtain ⟨W,wm,wr⟩ := select jr (fun t tl => by
    obtain ⟨_,c,w,a,i,e,wa,ia,id'⟩ := (ld t).mp tl
    exact ⟨_,(fm.2 _ id').1,c,w,a,i,e,wa,ia,(fm.2 _ id').2⟩)
  have val (c w : V.obj) (lt : V.mem (V.ordered c w) L) :
      V.atPair F (V.ordered c (V.app α w)) (V.app W (V.ordered c w)) := by
    obtain ⟨d,v,a,_,e,va,rfl,fa⟩ := wr _ lt
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (map_at am va).symm ▸ fa
  refine ⟨L,W,wm,fun t tl => ((ld t).mp tl).1,field,?_⟩
  intro c w x cc ww
  constructor
  · intro wx
    have fe := val c w (pair_domain wm wx).1
    rw [map_at wm wx] at fe
    exact fe
  · intro fx
    have lt := (field _ _ cc ww).mpr (pair_domain fm fx).1
    have eq := (map_at fm (val _ _ lt)).symm.trans (map_at fm fx)
    exact eq ▸ (wm.2 _ lt).2

/-- Coherence under support enlargement.  Equality of the moving values
is needed only at the addresses actually used by this word.  The ambient
assignment codomains, movement maps, and stocks may differ. -/
theorem sharp_actual_em_word_coherence {U U' B γ A w a a' H H' : V.obj}
    (supported : sharpEMSupportedWord V B γ A w)
    (am : V.Map a V.omega U) (am' : V.Map a' V.omega U')
    (move : ∀ n i, V.mem n V.omega → V.mem i B → V.atPair w n (V.ordered V.empty i) →
      V.app a n = V.app H i ∧ V.app a' n = V.app H' i ∧ V.app H i = V.app H' i)
    (fixed : ∀ n x, V.mem n V.omega → (V.mem x γ ∨ x = A) →
      V.atPair w n (V.ordered (V.succ V.empty) x) → V.app a n = x ∧ V.app a' n = x) :
    a = a' := by
  have eq (n : V.obj) (nn : V.mem n V.omega) : V.app a n = V.app a' n := by
    rcases supported _ nn with ⟨i,ib,wi⟩|⟨x,xf,wx⟩
    · obtain ⟨e,e',agree⟩ := move n i nn ib wi
      exact e.trans (agree.trans e'.symm)
    · obtain ⟨e,e'⟩ := fixed n x nn xf wx
      exact e.trans e'.symm
  apply V.laws.ext
  intro p
  constructor
  · intro pa
    obtain ⟨n,nn,rfl⟩ := am.1 _ pa
    rw [eq _ nn]
    exact (am'.2 _ nn).2
  · intro pa
    obtain ⟨n,nn,rfl⟩ := am'.1 _ pa
    rw [← eq _ nn]
    exact (am.2 _ nn).2

/-- For any literally named value z below the bound, a term evaluated
into z has a same-graph named representative.  The equality of terms
is read modulo precisely the same map W, not via a fresh evaluation. -/
theorem sharp_actual_em_predecessor_in_same_graph {U L W Fixed C γ t z : V.obj}
    (wm : V.Map W L U) (cm : V.Map C Fixed L) (gf : V.sub γ Fixed)
    (named : ∀ x, V.mem x Fixed → V.app W (V.app C x) = x)
    (tl : V.mem t L) (zt : V.app W t = z) (zg : V.sub z γ) :
    (∀ i, V.mem i z → V.mem (V.app W (V.app C i)) (V.app W t)) ∧
    ∀ r, V.mem r L → V.mem (V.app W r) (V.app W t) →
      ∃ i, V.mem i z ∧ V.mem i γ ∧ V.mem (V.app C i) L ∧
        V.atPair W r i ∧ V.atPair W (V.app C i) i ∧ V.atPair W t z := by
  constructor
  · intro i iz
    rwa [named i (gf _ (zg _ iz)),zt]
  · intro r rl rt
    have iz : V.mem (V.app W r) z := zt ▸ rt
    have iF := gf _ (zg _ iz)
    have ci := (cm.2 _ iF).1
    have edge := (wm.2 _ ci).2
    rw [named _ iF] at edge
    exact ⟨_,iz,zg _ iz,ci,(wm.2 _ rl).2,edge,zt ▸ (wm.2 _ tl).2⟩

end IU13B2.Dyadic.InternalTree.Loom

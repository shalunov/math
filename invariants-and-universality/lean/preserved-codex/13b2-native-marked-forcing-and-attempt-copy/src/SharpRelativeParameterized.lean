import SharpRelativeRecursion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Step : V.obj → V.obj → Prop}

theorem relative_history_parameter_definable {Op : V.obj → V.obj → V.obj → Prop}
    (stepDef : ∀ p i j, V.D (fun s => Op (s p) (s i) (s j))) (p i j : Nat) :
    V.D (fun s => relativeHistory V (Op (s p)) (s i) (s j)) := by
  unfold relativeHistory relativeHistoryRule
  repeat first
    | exact ⟨.bot, fun _ => Iff.rfl⟩
    | apply D.atom
    | apply D.atPair
    | apply D.graph
    | apply D.succEq
    | apply D.both
    | apply D.iff
    | apply D.neg
    | apply D.imp
    | apply D.some
    | apply D.every
    | apply stepDef

theorem relative_last_parameter_definable {Op : V.obj → V.obj → V.obj → Prop}
    (stepDef : ∀ p i j, V.D (fun s => Op (s p) (s i) (s j))) (p i j : Nat) :
    V.D (fun s => relativeLast V (Op (s p)) (s i) (s j)) := by
  unfold relativeLast
  apply D.some
  exact (relative_history_parameter_definable stepDef (p+1) (i+1) 0).both
    (D.atPair V 0 (i+1) (j+1))

private theorem pre {a i b : V.obj} (oa : V.Ordinal a)
    (hi : V.mem i (V.succ a)) (hb : V.mem b i) : V.mem b a := by
  rcases (V.mem_succ _ _).mp hi with h|rfl
  · exact oa.1 _ h _ hb
  · exact hb

private theorem at_succ (a : V.obj) : V.mem a (V.succ a) :=
  (V.mem_succ _ _).mpr (.inr rfl)
private theorem below_succ {a b : V.obj} (h : V.mem b a) : V.mem b (V.succ a) :=
  (V.mem_succ _ _).mpr (.inl h)

/-- Collect exactly the preceding relative values by internal Replacement. -/
private theorem relative_collect {a : V.obj} (oa : V.Ordinal a)
    (param : V.obj) {Op : V.obj → V.obj → V.obj → Prop}
    (stepDef : ∀ p i j, V.D (fun s => Op (s p) (s i) (s j)))
    (unique : ∀ z x y, Op param z x → Op param z y → x = y)
    (old : ∀ i, V.mem i a → ∃ y, relativeLast V (Op param) i y) :
    ∃ F W, V.Map F a W ∧ (∀ i, V.mem i a → relativeLast V (Op param) i (V.app F i)) ∧
      ∀ x, V.mem x W ↔ ∃ i, V.mem i a ∧ relativeLast V (Op param) i x := by
  obtain ⟨φ,hφ⟩ := relative_last_parameter_definable stepDef 2 1 0
  have spec (i x : V.obj) : φ.holds V.mem (push x (push i (V.env param))) ↔ relativeLast V (Op param) i x :=
    hφ (push x (push i (V.env param)))
  obtain ⟨W,hW⟩ := V.laws.replacement φ (V.env param) a (fun i hi => by
    obtain ⟨x,k⟩ := old i hi
    exact ⟨x,(spec i x).mpr k,fun y hy => relative_last_unique (ord_mem oa hi) unique ((spec i y).mp hy) k⟩)
  have rw' (x : V.obj) : V.mem x W ↔ ∃ i, V.mem i a ∧ relativeLast V (Op param) i x :=
    (hW x).trans (exists_congr fun i => and_congr_right fun _ => spec i x)
  obtain ⟨F,r⟩ := V.relate a W (V.env param)
    (fun s => relativeLast V (Op (s 2)) (s 0) (s 1)) (relative_last_parameter_definable stepDef 5 0 1)
  change V.Rel a W F (relativeLast V (Op param)) at r
  obtain ⟨m,read⟩ := r.map (fun i hi => by
    obtain ⟨x,k⟩ := old i hi
    exact ⟨x,(rw' _).mpr ⟨i,hi,k⟩,k,fun y _ p => relative_last_unique (ord_mem oa hi) unique p k⟩)
  exact ⟨F,W,m,read,rw'⟩

/-- Append one chosen next set to the genuine accumulated graph. -/
private theorem relative_append {a F W : V.obj} (m : V.Map F a W) (x : V.obj) :
    ∃ H Z, V.Map H (V.succ a) Z ∧
      (∀ i, V.mem i a → V.app H i = V.app F i) ∧ V.app H a = x := by
  let Z := V.sUnion (V.pair W (V.singleton x))
  have mz (y : V.obj) : V.mem y Z ↔ V.mem y W ∨ y = x := by
    change V.mem y (V.sUnion (V.pair W (V.singleton x))) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨z,hz,hy⟩
      rcases (V.laws.pair_spec _ _ _).mp hz with rfl|rfl
      · exact .inl hy
      · exact .inr (((V.laws.pair_spec _ _ _).mp hy).elim id id)
    · rintro (h|rfl)
      · exact ⟨W,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  obtain ⟨H,h⟩ := V.relate (V.succ a) Z (push a (push x (V.env F)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1)))
    (by int16410)
  change V.Rel (V.succ a) Z H (fun i y => (i = a ∧ y = x) ∨
    (V.mem i a ∧ V.atPair F i y)) at h
  have old (i y : V.obj) (hi : V.mem i a)
      (w : (i = a ∧ y = x) ∨ (V.mem i a ∧ V.atPair F i y)) :
      y = V.app F i := by
    rcases w with ⟨rfl,_⟩|⟨_,e⟩
    · exact (not_self V _ hi).elim
    · exact (map_at m e).symm
  have top (y : V.obj)
      (w : (a = a ∧ y = x) ∨ (V.mem a a ∧ V.atPair F a y)) : y = x :=
    w.elim And.right (fun t => (not_self V _ t.1).elim)
  obtain ⟨map,read⟩ := h.map (fun i hi => by
    rcases (V.mem_succ _ _).mp hi with j|rfl
    · exact ⟨V.app F i,(mz _).mpr (.inl (m.2 i j).1),.inr ⟨j,(m.2 i j).2⟩,
        fun y _ w => old i y j w⟩
    · exact ⟨x,(mz _).mpr (.inr rfl),.inl ⟨rfl,rfl⟩,fun y _ w => top y w⟩)
  exact ⟨H,Z,map,fun i hi => old i _ hi (read i (below_succ hi)),top _ (read a (at_succ a))⟩

private theorem transfer_rule {a F H x : V.obj}
    (same : ∀ i y, V.mem i a → (V.atPair F i y ↔ V.atPair H i y)) :
    relativeHistoryRule V Step a F x → relativeHistoryRule V Step a H x := by
  rintro ⟨succ,lim⟩
  refine ⟨fun b y hb eq h => succ b y hb eq ((same b y hb).mpr h),?_⟩
  intro no u
  exact (lim no u).trans (exists_congr fun b => exists_congr fun y =>
    and_congr_right fun hb => and_congr (same b y hb) Iff.rfl)

/-- All internal ordinal-length histories exist for an internally
definable functional successor operator, hence this is genuine
transfinite Replacement/Foundation, not recursion on external ordinals. -/
theorem relative_history_with_parameter (param : V.obj)
    {Op : V.obj → V.obj → V.obj → Prop}
    (stepDef : ∀ p i j, V.D (fun s => Op (s p) (s i) (s j)))
    (unique : ∀ z x y, Op param z x → Op param z y → x = y)
    (total : ∀ z, ∃ x, Op param z x) {a : V.obj} (oa : V.Ordinal a) :
    ∃ F, relativeHistory V (Op param) a F := by
  have extend (b : V.obj) (ob : V.Ordinal b)
      (old : ∀ i, V.mem i b → ∃ x, relativeLast V (Op param) i x) :
      ∃ x, relativeLast V (Op param) b x := by
    obtain ⟨F,W,m,previous,exactW⟩ := relative_collect ob param stepDef unique old
    have rules (i : V.obj) (hi : V.mem i b) :
        relativeHistoryRule V (Op param) i F (V.app F i) := by
      obtain ⟨G,g,vg⟩ := previous i hi
      have agree (j y : V.obj) (hj : V.mem j i) :
          V.atPair G j y ↔ V.atPair F j y := by
        have jb := ob.1 _ hi _ hj
        obtain ⟨L,hl,e⟩ := previous j jb
        have same := relative_history_coherent (ord_mem ob hi) (ord_mem ob jb)
          unique g hl j (below_succ hj) (at_succ j)
        obtain ⟨_,_,rfl,mg,_⟩ := g
        obtain ⟨_,_,rfl,ml,_⟩ := hl
        have z := same.trans (map_at ml e)
        exact ⟨fun h => ((map_at mg h).symm.trans z) ▸ (m.2 j jb).2,
          fun h => ((map_at m h).symm.trans z.symm) ▸ (mg.2 j (below_succ hj)).2⟩
      obtain ⟨_,_,rfl,mg,rg⟩ := g
      exact transfer_rule agree (rg _ _ vg)
    have next : ∃ x, relativeHistoryRule V (Op param) b F x := by
      by_cases con : ∃ i, V.mem i b ∧ b = V.succ i
      · obtain ⟨i,hi,eq⟩ := con
        obtain ⟨x,hx⟩ := total (V.app F i)
        refine ⟨x,?_,fun no => (no ⟨i,hi,eq⟩).elim⟩
        intro j y hj z fy
        have ieq : i = j := by
          have a := (V.mem_succ j i).mp (z ▸ hi)
          rcases a with h|h
          · have bad : V.mem j i := (V.mem_succ i j).mp (eq ▸ hj) |>.resolve_right
              (fun r => (not_self V _ (r ▸ h)).elim)
            exact (not_self V _ (ob.2.1 i hi _ bad _ h)).elim
          · exact h
        exact (map_at m (ieq.symm ▸ fy)) ▸ hx
      · refine ⟨V.sUnion W,fun i _ hi e _ => (con ⟨i,hi,e⟩).elim,fun _ u => ?_⟩
        rw [V.laws.union_spec]
        constructor
        · rintro ⟨y,hy,uy⟩
          obtain ⟨i,hi,rv⟩ := (exactW y).mp hy
          have e := relative_last_unique (ord_mem ob hi) unique (previous i hi) rv
          exact ⟨i,y,hi,e ▸ (m.2 i hi).2,uy⟩
        · rintro ⟨i,y,hi,fy,uy⟩
          exact ⟨y,(map_at m fy) ▸ (m.2 i hi).1,uy⟩
    obtain ⟨x,hx⟩ := next
    obtain ⟨H,Z,mh,same,last⟩ := relative_append m x
    have graphEq (j y : V.obj) (hj : V.mem j b) :
        V.atPair F j y ↔ V.atPair H j y :=
      ⟨fun f => ((same j hj).trans (map_at m f)) ▸ (mh.2 j (below_succ hj)).2,
        fun h => ((same j hj).symm.trans (map_at mh h)) ▸ (m.2 j hj).2⟩
    refine ⟨x,H,⟨_,Z,rfl,mh,?_⟩,last ▸ (mh.2 b (at_succ b)).2⟩
    intro i y hy
    have ib := (pair_domain mh hy).1
    have e := map_at mh hy
    rcases (V.mem_succ _ _).mp ib with hi|rfl
    · have past (j z : V.obj) (ji : V.mem j i) := graphEq j z (ob.1 _ hi _ ji)
      exact (((same i hi).symm.trans e) ▸ transfer_rule past (rules i hi))
    · exact ((last.symm.trans e) ▸ transfer_rule graphEq hx)
  obtain ⟨B,hB⟩ := V.cut (V.succ a) (V.env param)
    (fun s => ¬ ∃ x, relativeLast V (Op (s 1)) (s 0) x)
    ((D.some (R := fun s x => relativeLast V (Op (s 1)) (s 0) x)
      (relative_last_parameter_definable stepDef 2 1 0)).neg)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ ¬ ∃ x, relativeLast V (Op param) i x at hB
  apply Classical.byContradiction
  intro bad
  have haB := (hB a).mpr ⟨at_succ a,fun ⟨_,F,hF,_⟩ => bad ⟨F,hF⟩⟩
  obtain ⟨b,hb,min⟩ := V.laws.foundation B (nonempty_set haB)
  obtain ⟨ba,notLast⟩ := (hB b).mp hb
  have ob : V.Ordinal b := by
    rcases (V.mem_succ _ _).mp ba with q|rfl
    · exact ord_mem oa q
    · exact oa
  exact notLast (extend b ob (fun i hi => Classical.byContradiction
    (fun no => min i hi ((hB i).mpr ⟨below_succ (pre oa ba hi),no⟩))))

end IU13B2.Dyadic.InternalTree.Loom

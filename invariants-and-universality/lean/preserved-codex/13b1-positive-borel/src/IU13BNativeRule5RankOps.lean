import IU13BWStrong
import IU13BEmbPairs

/- Isolated Rule 5 adaptation of the rank lemmas at
e6547f07c0a1db313632dc46dc61242e8cc46272. The proof of successor
closure uses larger and next_ordinal from the checked lower layer.
Only the inaccessible or explicitly limit rank has successor closure. -/
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {M : ZFCModel.{0}} {κ H a b : M.obj}

-- UpperRankStage
theorem inaccessible_succ_mem (h : Inaccessible M κ) (ha : M.mem a κ) :
    M.mem (M.succ a) κ := by
  obtain ⟨b,hb,ab⟩ := larger ⟨h.1,.inr h.2.1⟩ ha
  have sub : M.sub (M.succ a) b := by
    intro x hx
    exact ((M.mem_succ _ _).mp hx).elim (fun q => (ord_mem h.1.1 hb).1 _ ab _ q)
      (fun e => e.symm ▸ ab)
  rcases ord_compare (next_ordinal (ord_mem h.1.1 ha)) (ord_mem h.1.1 hb) with q|q
  · exact (M.laws.ext _ _ (fun x => ⟨sub x,q x⟩)).symm ▸ hb
  · exact h.1.1.1 _ hb _ q

theorem rank_subset_mem (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) (s : M.sub b a) : M.mem b (M.app H κ) := by
  obtain ⟨i, hi, hb⟩ := (v.2 _ (at_top _ _) _).mp ha
  exact (v.2 _ (at_top _ _) _).mpr ⟨i,hi,fun x hx => hb _ (s _ hx)⟩

theorem rank_omega_mem (h : Inaccessible M κ) (v : levels M κ H) :
    M.mem M.omega (M.app H κ) :=
  (v.2 _ (at_top _ _) _).mpr ⟨M.omega,h.2.1,v.ordinals h.1.1 (below_top h.2.1)⟩

theorem rank_union_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) : M.mem (M.sUnion a) (M.app H κ) := by
  obtain ⟨i,hi,sub⟩ := (v.2 _ (at_top _ _) _).mp ha
  refine (v.2 _ (at_top _ _) _).mpr ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := (M.laws.union_spec _ _).mp hx
  exact v.trans h.1.1 (below_top hi) _ (sub _ hy) _ hxy

theorem rank_power_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) : M.mem (M.power a) (M.app H κ) := by
  obtain ⟨i,hi,sub⟩ := (v.2 _ (at_top _ _) _).mp ha
  have si := inaccessible_succ_mem h hi
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ i,si,?_⟩
  intro x hx
  exact (v.2 _ (below_top si) _).mpr
    ⟨i,at_top _ _,fun w hw => sub _ ((M.laws.power_spec _ _).mp hx _ hw)⟩

theorem rank_pair_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) (hb : M.mem b (M.app H κ)) :
    M.mem (M.pair a b) (M.app H κ) := by
  obtain ⟨i,hi,sa⟩ := (v.2 _ (at_top _ _) _).mp ha
  obtain ⟨j,hj,sb⟩ := (v.2 _ (at_top _ _) _).mp hb
  have common : ∃ n, M.mem n κ ∧ M.sub a (M.app H n) ∧ M.sub b (M.app H n) := by
    rcases h.1.1.2.2 _ _ hi hj with eq|lt|lt
    · exact ⟨i,hi,sa,eq.symm ▸ sb⟩
    · exact ⟨j,hj,fun x hx => v.mono h.1.1 (below_top hj) lt _ (sa _ hx),sb⟩
    · exact ⟨i,hi,sa,fun x hx => v.mono h.1.1 (below_top hi) lt _ (sb _ hx)⟩
  obtain ⟨n,hn,sa,sb⟩ := common
  have sn := inaccessible_succ_mem h hn
  have ma := (v.2 _ (below_top sn) a).mpr ⟨n,at_top _ _,sa⟩
  have mb := (v.2 _ (below_top sn) b).mpr ⟨n,at_top _ _,sb⟩
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ n,sn,?_⟩
  intro x hx
  exact ((M.laws.pair_spec _ _ _).mp hx).elim (fun q => q.symm ▸ ma) (fun q => q.symm ▸ mb)

-- Signature used by RelayWoodinTypeBankMountNative
theorem inaccessible_no_last_rank {V : ZFCModel.{0}} {δ : V.obj}
    (h : Inaccessible V δ) :
    ∀ α, V.mem α δ → V.mem (V.succ α) δ :=
  fun _ ha => inaccessible_succ_mem h ha

-- UpperRankFormula
/-- A model-coded map between members of the actual rank domain is itself
a member. The bound is a fixed two-step successor of one common lower level. -/
theorem rank_map_mem (h : Inaccessible M κ) (v : levels M κ H)
    {A B f : M.obj} (ha : M.mem A (M.app H κ)) (hb : M.mem B (M.app H κ))
    (mf : M.Map f A B) : M.mem f (M.app H κ) := by
  obtain ⟨i,hi,sa⟩ := (v.2 _ (at_top _ _) _).mp ha
  obtain ⟨j,hj,sb⟩ := (v.2 _ (at_top _ _) _).mp hb
  have common : ∃ n, M.mem n κ ∧ M.sub A (M.app H n) ∧ M.sub B (M.app H n) := by
    rcases h.1.1.2.2 _ _ hi hj with eq|lt|lt
    · exact ⟨i,hi,sa,eq.symm ▸ sb⟩
    · exact ⟨j,hj,fun x hx => v.mono h.1.1 (below_top hj) lt _ (sa _ hx),sb⟩
    · exact ⟨i,hi,sa,fun x hx => v.mono h.1.1 (below_top hi) lt _ (sb _ hx)⟩
  obtain ⟨n,hn,sa,sb⟩ := common
  have n1 := inaccessible_succ_mem h hn
  have n2 := inaccessible_succ_mem h n1
  have pair_at {i x y : M.obj} (hi : M.mem (M.succ i) κ)
      (hx : M.mem x (M.app H i)) (hy : M.mem y (M.app H i)) :
      M.mem (M.pair x y) (M.app H (M.succ i)) := by
    refine (v.2 _ (below_top hi) _).mpr ⟨i,at_top _ _,?_⟩
    intro z hz
    rcases (M.laws.pair_spec _ _ _).mp hz with eq|eq
    · exact eq.symm ▸ hx
    · exact eq.symm ▸ hy
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ (M.succ n),n2,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mf.1 _ ht
  have p := sa _ hx
  have q := sb _ (mf.2 _ hx).1
  exact pair_at n2 (pair_at n1 p p) (pair_at n1 p q)

-- RelayTypeBankRankBoundNative
private theorem level_pair_succ {V : ZFCModel.{0}} {δ H α x y : V.obj}
    (h : levels V δ H) (next : V.mem (V.succ α) (V.succ δ))
    (hx : V.mem x (V.app H α)) (hy : V.mem y (V.app H α)) :
    V.mem (V.pair x y) (V.app H (V.succ α)) :=
  (h.2 _ next _).mpr ⟨α,at_top _ _,fun z hz =>
    ((V.laws.pair_spec x y z).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

/-- The real Kuratowski pairing of two entries below a limit rank
remains below that same rank, without a common external rank bound. -/
theorem rank_limit_closed_ordered {V : ZFCModel.{0}} {δ H x y : V.obj}
    (h : levels V δ H) (o : V.Ordinal δ)
    (lim : ∀ α, V.mem α δ → V.mem (V.succ α) δ)
    (xδ : V.mem x (V.app H δ)) (yδ : V.mem y (V.app H δ)) :
    V.mem (V.ordered x y) (V.app H δ) := by
  obtain ⟨a,ad,xa⟩ := (h.2 _ (at_top _ _) _).mp xδ
  obtain ⟨b,bd,yb⟩ := (h.2 _ (at_top _ _) _).mp yδ
  obtain ⟨c,cd,ac,bc⟩ : ∃ c, V.mem c δ ∧ (a = c ∨ V.mem a c) ∧ (b = c ∨ V.mem b c) := by
    rcases o.2.2 _ _ ad bd with eq|lt|lt
    · subst b
      exact ⟨a,ad,.inl rfl,.inl rfl⟩
    · exact ⟨b,bd,.inr lt,.inl rfl⟩
    · exact ⟨a,ad,.inl rfl,.inr lt⟩
  have d₁ := lim _ cd
  have d₂ := lim _ d₁
  have d₃ := lim _ d₂
  have inc_a : V.sub (V.app H a) (V.app H c) := by
    rcases ac with eq|lt
    · subst a
      exact fun _ p => p
    · exact h.mono o (below_top cd) lt
  have inc_b : V.sub (V.app H b) (V.app H c) := by
    rcases bc with eq|lt
    · subst b
      exact fun _ p => p
    · exact h.mono o (below_top cd) lt
  have xc := (h.2 _ (below_top d₁) _).mpr ⟨c,at_top _ _,fun z hz => inc_a _ (xa z hz)⟩
  have yc := (h.2 _ (below_top d₁) _).mpr ⟨c,at_top _ _,fun z hz => inc_b _ (yb z hz)⟩
  have xx := level_pair_succ h (below_top d₂) xc xc
  have xy := level_pair_succ h (below_top d₂) xc yc
  exact h.sub_top o (below_top d₃) _ (level_pair_succ h (below_top d₃) xx xy)

theorem product_sub_limit_rank {V : ZFCModel.{0}} {δ H A B P : V.obj}
    (h : levels V δ H) (o : V.Ordinal δ)
    (lim : ∀ α, V.mem α δ → V.mem (V.succ α) δ)
    (a : V.sub A (V.app H δ)) (b : V.sub B (V.app H δ)) (p : V.Product A B P) :
    V.sub P (V.app H δ) := by
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
  exact rank_limit_closed_ordered h o lim (a _ hx) (b _ hy)

end IU13B1.RankClock.Rule5

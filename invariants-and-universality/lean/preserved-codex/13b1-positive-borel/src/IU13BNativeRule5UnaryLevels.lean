import IU13BNativeRule5Critical
import IU13BNativeRule5RankOps

/- Isolated level transfer and agreement from IU13BEmbRelative and
IU13BEmbImage, using the checked Critical.Link graph formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B1.RankClock.Critical
namespace IU13B1.RankClock.Rule5.Unary
universe u

section
variable {M : ZFCModel.{u}} {X N j δ V a A : M.obj}

theorem edge_mem (tx : M.isTrans X) (mv : M.mem V X) (p : M.atPair V a A) :
    M.mem A X := by
  have link := tx _ mv _ p
  have pair := tx _ link (M.pair a A) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tx _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))

def FormulaLevels (M : ZFCModel.{u}) (X δ V : M.obj) :=
  ∀ a, M.mem a X → M.mem a δ →
    (∃ A, M.mem A X ∧ Link M X V a A) ∧
    ∀ A, M.mem A X → Link M X V a A → ∀ z, M.mem z X →
      (M.mem z A ↔ ∃ b, M.mem b X ∧ M.mem b a ∧
        ∃ B, M.mem B X ∧ Link M X V b B ∧ ∀ t, M.mem t X → M.mem t z → M.mem t B)

theorem dMainLink (M : ZFCModel.{u}) :
    Adm M (fun X v => Link M X (v 2) (v 1) (v 3)) := by
  have l := ((member M 9 7).iff ((equal M 9 1).or (equal M 9 1))).all 9
  have r := ((member M 9 8).iff ((equal M 9 1).or (equal M 9 3))).all 9
  have e := ((member M 9 6).iff ((equal M 9 7).or (equal M 9 8))).all 9
  exact ((((member M 6 2).and (l.and (r.and e))).some 8).some 7).some 6

theorem dFormulaLevels (M : ZFCModel.{u}) :
    Adm M (fun X v => FormulaLevels M X (v 0) (v 2)) := by
  have incl := ((member M 7 6).imp (member M 7 5)).all 7
  have prior := ((member M 4 1).and (((dLink M).and incl).some 5)).some 4
  have record := ((dMainLink M).imp (((member M 6 3).iff prior).all 6)).all 3
  exact ((member M 1 0).imp (((dMainLink M).some 3).and record)).all 1

def RelativeLevels (M : ZFCModel.{u}) (X δ V : M.obj) :=
  ∀ a, M.mem a δ →
    (∃ A, M.atPair V a A) ∧
    ∀ A, M.atPair V a A → ∀ z, M.mem z X →
      (M.mem z A ↔ ∃ b, M.mem b a ∧ ∃ B, M.atPair V b B ∧ M.sub z B)

theorem formula_iff (tx : M.isTrans X) (md : M.mem δ X) (mv : M.mem V X) :
    FormulaLevels M X δ V ↔ RelativeLevels M X δ V := by
  constructor
  · intro h a ha
    have ma := tx _ md _ ha
    obtain ⟨⟨A,mA,p⟩,t⟩ := h a ma ha
    refine ⟨⟨_,(link_iff tx mv ma mA).mp p⟩,fun W w z mz => ?_⟩
    have mw := edge_mem tx mv w
    rw [t _ mw ((link_iff tx mv ma mw).mpr w) z mz]
    constructor
    · rintro ⟨b,mb,ba,B,mB,r,s⟩
      exact ⟨_,ba,_,(link_iff tx mv mb mB).mp r,fun y l => s y (tx _ mz _ l) l⟩
    · rintro ⟨b,ba,B,r,s⟩
      have mb := tx _ ma _ ba
      have mB := edge_mem tx mv r
      exact ⟨b,mb,ba,B,mB,(link_iff tx mv mb mB).mpr r,fun y _ => s y⟩
  · intro h a ma ha
    obtain ⟨⟨A,p⟩,t⟩ := h a ha
    have mA := edge_mem tx mv p
    refine ⟨⟨_,mA,(link_iff tx mv ma mA).mpr p⟩,fun W mw w z mz => ?_⟩
    rw [t _ ((link_iff tx mv ma mw).mp w) z mz]
    constructor
    · rintro ⟨b,ba,B,r,s⟩
      have mb := tx _ ma _ ba
      have mB := edge_mem tx mv r
      exact ⟨b,mb,ba,B,mB,(link_iff tx mv mb mB).mpr r,fun y _ => s y⟩
    · rintro ⟨b,mb,ba,B,mB,r,s⟩
      exact ⟨_,ba,_,(link_iff tx mv mb mB).mp r,fun y l => s y (tx _ mz _ l) l⟩

theorem relative (X : M.obj) (v : levels M δ V) (o : M.Ordinal δ) :
    RelativeLevels M X δ V := by
  obtain ⟨_,m⟩ := v.1
  intro a ha
  refine ⟨⟨_,(m.2 _ (below_top ha)).2⟩,fun A p z _ => ?_⟩
  rw [← map_at m p,v.2 _ (below_top ha)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro ba
  exact ⟨fun s => ⟨_,(m.2 _ (below_top (o.1 _ ha _ ba))).2,s⟩,by
    rintro ⟨B,r,s⟩
    rwa [map_at m r]⟩

theorem transfer_levels (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (md : M.mem δ X) (mv : M.mem V X)
    (v : levels M δ V) (o : M.Ordinal δ) :
    RelativeLevels M N (M.app j δ) (M.app j V) :=
  (formula_iff tn (e.1.2 _ md).1 (e.1.2 _ mv).1).mp
    ((e.transfer3 (dFormulaLevels M) md md mv).mp
      ((formula_iff tx md mv).mpr (relative X v o)))

end

section
variable {M : ZFCModel.{u}} {θ δ V H N j F η w a A : M.obj}

theorem RelativeLevels.agree (r : RelativeLevels M N η F)
    (tn : M.isTrans N) (mf : M.mem F N)
    (o : M.Ordinal θ) (h : levels M θ H)
    (lt : M.mem w θ) (inside : M.sub (M.succ w) η)
    (incl : M.sub (M.app H w) N) (le : M.mem a (M.succ w)) :
    M.atPair F a A ↔ A = M.app H a := by
  have ow := ord_mem o lt
  have toθ (b) (l : M.mem b (M.succ w)) : M.mem b (M.succ θ) :=
    ((M.mem_succ _ _).mp l).elim (fun m => below_top (o.1 _ lt _ m))
      (fun e => e.symm ▸ below_top lt)
  have covered (b) (l : M.mem b (M.succ w)) : M.sub (M.app H b) N := by
    rcases (M.mem_succ _ _).mp l with p|p
    · exact fun _ m => incl _ (h.mono o (below_top lt) p _ m)
    · rwa [p]
  obtain ⟨_,m⟩ := h.1
  obtain ⟨D,d⟩ := M.cut (M.succ w) (push F (M.env H))
    (fun s => ∃ y z, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) z ∧ y ≠ z) (by int16410)
  change ∀ b, M.mem b D ↔ M.mem b (M.succ w) ∧
    ∃ y z, M.atPair F b y ∧ M.atPair H b z ∧ y ≠ z at d
  have bad {b y} (l : M.mem b (M.succ w)) (p : M.atPair F b y)
      (ne : y ≠ M.app H b) : M.mem b D :=
    (d b).mpr ⟨l,y,_,p,(m.2 _ (toθ b l)).2,ne⟩
  have uniq (Y) (p : M.atPair F a Y) : Y = M.app H a := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,hb,least⟩ := M.laws.foundation D (nonempty_set (bad le p ne))
    obtain ⟨l,y,z,f,g,diff⟩ := (d b).mp hb
    rw [← map_at m g] at diff
    have ih (c) (cb : M.mem c b) (u) (q : M.atPair F c u) : u = M.app H c :=
      Classical.byContradiction fun no =>
        least _ cb (bad (below_top (below_le ow l cb)) q no)
    apply diff
    apply M.laws.ext
    intro x
    have eq (mx : M.mem x N) : M.mem x y ↔ M.mem x (M.app H b) := by
      rw [(r b (inside _ l)).2 y f x mx,h.2 _ (toθ b l) x]
      apply exists_congr
      intro c
      apply and_congr_right
      intro cb
      constructor
      · rintro ⟨u,q,s⟩
        rwa [← ih _ cb _ q]
      · intro s
        obtain ⟨u,q⟩ := (r c (inside _ (below_top (below_le ow l cb)))).1
        exact ⟨u,q,by rwa [ih _ cb _ q]⟩
    exact ⟨fun q => (eq (tn _ (edge_mem tn mf f) _ q)).mp q,
      fun q => (eq (covered _ l _ q)).mpr q⟩
  refine ⟨uniq _,fun eq => ?_⟩
  obtain ⟨Y,p⟩ := (r a (inside _ le)).1
  rwa [eq,← uniq Y p]

end

variable {V : ZFCModel.{0}}

/-- A small code for the true hierarchy through b is already an
element of Vδ, independently of the height of the embedding source. -/
theorem stored_hierarchy {δ H b : V.obj}
    (ha : Inaccessible V δ) (h : levels V δ H) (bd : V.mem b δ) :
    ∃ F, levels V b F ∧ V.mem F (V.app H δ) := by
  have od := ha.1.1
  obtain ⟨F,fl⟩ := h.restrict od bd
  obtain ⟨_,fm⟩ := fl.1
  have sb := inaccessible_succ_mem ha bd
  have rs : V.mem (V.app H (V.succ b)) (V.app H δ) :=
    (h.2 _ (at_top _ _) _).mpr ⟨_,sb,fun _ x => x⟩
  refine ⟨F,fl,rank_map_mem ha h (h.ordinals od (at_top _ _) _ sb) rs ⟨fm.1,?_⟩⟩
  intro i ib
  refine ⟨?_,(fm.2 _ ib).2⟩
  rw [← h.agree fl od (below_top bd) ib]
  exact (h.2 _ (below_top sb) _).mpr ⟨i,ib,fun _ z => z⟩

/-- Coverage of Vα in the image of Vκ follows from the original
elementary map. The hierarchy truncated at κ+1 belongs to Vδ, so
an embedding source containing Vδ suffices even at height δ+1. -/
theorem image_rank_covers {δ H κ α X Y j : V.obj}
    (ha : Inaccessible V δ) (h : levels V δ H)
    (kd : V.mem κ δ) (ad : V.mem α δ)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (src : V.sub (V.app H δ) X) (tgt : V.sub (V.app H α) Y)
    (jump : V.mem α (V.app j κ)) :
    V.sub (V.app H α) (V.app j (V.app H κ)) := by
  have od := ha.1.1
  have bd := inaccessible_succ_mem ha kd
  obtain ⟨F,fl,fr⟩ := stored_hierarchy ha h bd
  have fx := src _ fr
  have kx := src _ (h.ordinals od (at_top _ _) _ kd)
  have bx := src _ (h.ordinals od (at_top _ _) _ bd)
  have bo := ord_mem od bd
  have image := transfer_levels e tx ty bx fx fl bo
  have krow : V.atPair F κ (V.app H κ) := by
    obtain ⟨_,fm⟩ := fl.1
    rw [h.agree fl od (below_top bd) (below_top (at_top _ _))]
    exact (fm.2 _ (below_top (at_top _ _))).2
  have read := e.atPair tx ty fx krow
  have jkb := (e.mem_iff kx bx).mpr (at_top _ _)
  have incl : V.sub (V.succ α) (V.app j (V.succ κ)) := by
    have tr := e.map_trans ty bx bo.1
    have lt := tr _ jkb _ jump
    intro b bb
    exact ((V.mem_succ _ _).mp bb).elim (fun q => tr _ lt _ q) (fun eq => eq.symm ▸ lt)
  intro x xa
  obtain ⟨b,ba,xs⟩ := (h.2 _ (below_top ad) _).mp xa
  have row := (image.agree ty (e.1.2 _ fx).1 od h ad incl tgt (below_top ba)).mpr rfl
  have bj := e.map_trans ty kx (ord_mem od kd).1 _ jump _ ba
  exact ((image _ jkb).2 _ read _ (tgt _ xa)).mpr ⟨b,bj,_,row,xs⟩

end IU13B1.RankClock.Rule5.Unary

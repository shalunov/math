import IUActualRelativeLeastDescriptions

/-! Comparisons on bounded stages. One relation records all previous
blocks by restriction. The uniform test needs no set of length κ. -/
noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside
open scoped Ordinal
universe u
attribute [local instance] structureOnX

namespace World
variable (W : World.{u}) {a b : Ordinal.{u}} {R S : ZFSet.{u}}

abbrev L (a : Ordinal.{u}) := W.level W.A a

def appendLt (d R x y : ZFSet.{u}) :=
  (x ∈ d ∧ (y ∉ d ∨ earlier R x y)) ∨
  (x ∉ d ∧ y ∉ d ∧ W.newLt d R x y)

def law (R : ZFSet.{u}) (a : Ordinal.{u}) :=
  ∀ i < a, ∀ x ∈ W.L (i+1), ∀ y ∈ W.L (i+1), earlier R x y ↔ W.appendLt (W.L i) R x y

def governs (r : ZFSet.{u} → ZFSet.{u} → Prop) (a : Ordinal.{u}) :=
  ∀ i < a, ∃ R : ZFSet.{u},
    (∀ x ∈ W.L i, ∀ y ∈ W.L i, r x y ↔ earlier R x y) ∧
    ∀ x ∈ W.L (i+1), ∀ y ∈ W.L (i+1), r x y ↔ W.appendLt (W.L i) R x y

def born (a : Ordinal.{u}) (x : ZFSet.{u}) (i : Ordinal.{u}) :=
  i < a ∧ x ∈ W.L (i+1) ∧ x ∉ W.L i

theorem birth (ha : a ≤ W.κ.ord) (x : ZFSet.{u}) (hx : x ∈ W.L a) : ∃ i, W.born a x i := by
  obtain ⟨_,t⟩ := W.firstStage
  obtain ⟨δ,⟨hδ,m⟩,_,_⟩ := t ⟨_,W.H.monotone _ ha hx⟩
  change x ∈ W.L δ at hδ
  have least (i) (h : x ∈ W.L i) : δ ≤ i := m (show i ∈ {_o | x ∈ W.L _o} from h)
  rcases stage_cases δ with rfl|⟨i,rfl⟩|lim
  · exact (ZFSet.notMem_empty x (W.H.zero W.A ▸ hδ)).elim
  · exact ⟨i,(Order.lt_succ i).trans_le (least a hx),hδ,fun h => (Order.lt_succ i).not_ge (least i h)⟩
  · obtain ⟨i,hi,h⟩ := (W.H.limit_iff W.A lim x).mp hδ
    exact (hi.not_ge (least i h)).elim

theorem governedOrder (ha : a ≤ W.κ.ord) {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (g : W.governs r a) : OnSet (W.L a) r := by
  induction a using WellFoundedLT.induction generalizing r with
  | ind a ih =>
    apply (StrictOn.ord (fun i => i < a)).blocks (W.born a)
    · intro x hx
      obtain ⟨i,h⟩ := W.birth ha x hx
      exact ⟨i,h.1,h⟩
    · rintro x y i j _ _ ⟨_,hx,_⟩ ⟨hj,hy,ny⟩ l
      obtain ⟨R,_,t⟩ := g j hj
      have old : x ∈ W.L j := W.H.monotone _ (Order.succ_le_of_lt l) hx
      have both : x ∈ W.L (j+1) := W.H.monotone _ (Order.lt_succ j).le old
      rw [t x both y hy,t y hy x both]
      exact ⟨.inl ⟨old,.inl ny⟩,fun h => h.elim (fun e => ny e.1) (fun e => e.2.1 old)⟩
    · intro i hi
      obtain ⟨R,u,t⟩ := g i hi
      have ord : OnSet (W.L i) r :=
        ih i hi (hi.le.trans ha) fun j hj => g j (hj.trans hi)
      have prior : OnSet (W.L i) (earlier R) :=
        ord.pull (fun x y => x = y) (fun _ hx => ⟨_,hx,rfl⟩)
          (fun _ _ e f => e.trans f.symm) (by rintro x y _ _ hx hy rfl rfl; exact (u _ hx _ hy).symm)
      let P := fun x => x ∈ W.L a ∧ W.born a x i
      have N : StrictOn P (W.newLt (W.L i) R) := W.newOrder (W.stage_mem (hi.trans_le ha))
        prior fun x h => ⟨W.H.monotone _ ha h.1,(W.H.succ _ _ _).mp h.2.2.1⟩
      apply N.pull (fun x y => x = y) (fun _ hx => ⟨_,hx,rfl⟩)
        (fun _ _ e f => e.trans f.symm)
      rintro x y _ _ ⟨_,_,hx,nx⟩ ⟨_,_,hy,ny⟩ rfl rfl
      rw [t x hx y hy]
      simp only [appendLt,nx,ny,not_false_eq_true,false_and,true_and,false_or]

theorem lawOrder (ha : a ≤ W.κ.ord) (h : W.law R a) : OnSet (W.L a) (earlier R) :=
  W.governedOrder ha fun i hi => ⟨R,fun _ _ _ _ => Iff.rfl,h i hi⟩

theorem append_congr {d : ZFSet.{u}} (x y : ZFSet.{u})
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j) :
    W.appendLt d R x y ↔ W.appendLt d S x y := by
  unfold appendLt
  rw [W.newLt_congr x y agree]
  refine or_congr (and_congr_right fun hx => ?_) Iff.rfl
  by_cases hy : y ∈ d
  · rw [agree x hx y hy]
  · exact iff_of_true (.inl hy) (.inl hy)

theorem overlap (ha : a ≤ W.κ.ord) (h : W.law R a) (g : W.law S a) :
    ∀ x ∈ W.L a, ∀ y ∈ W.L a, earlier R x y ↔ earlier S x y := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x hx y hy
    obtain ⟨i,hi,xi,_⟩ := W.birth ha x hx
    obtain ⟨j,hj,yj,_⟩ := W.birth ha y hy
    let k := max i j
    have hk := max_lt hi hj
    have u : x ∈ W.L (k+1) := W.H.monotone _ (Order.succ_le_succ (le_max_left i j)) xi
    have v : y ∈ W.L (k+1) := W.H.monotone _ (Order.succ_le_succ (le_max_right i j)) yj
    rw [h k hk x u y v,g k hk x u y v]
    exact W.append_congr x y (ih k hk (hk.le.trans ha) (fun l hl => h l (hl.trans hk))
      (fun l hl => g l (hl.trans hk)))

theorem law_of_agree (h : W.law R a)
    (e : ∀ x ∈ W.L a, ∀ y ∈ W.L a, earlier S x y ↔ earlier R x y) : W.law S a := by
  intro i hi x hx y hy
  have f := W.H.monotone W.A (Order.succ_le_of_lt hi)
  rw [e x (f hx) y (f hy),h i hi x hx y hy]
  exact W.append_congr x y fun j hj k hk =>
    (e j (W.H.monotone _ hi.le hj) k (W.H.monotone _ hi.le hk)).symm

/-- Satisfaction of the parameter-free level test, guarded by ordinality. -/
def atLevel (i d : ZFSet.{u}) := i.IsOrdinal ∧ d = W.L i.rank

def supported (R d : ZFSet.{u}) :=
  ∀ z : W.X, z.val ∈ R → ∃ x y : W.X, x.val ∈ d ∧ y.val ∈ d ∧ z.val = ZFSet.pair x.val y.val

def checksStep (R i : ZFSet.{u}) :=
  ∃ d t : W.X, W.atLevel i d.val ∧ W.atLevel (insert i i) t.val ∧
    ∀ x y : W.X, x.val ∈ t.val → y.val ∈ t.val →
      (earlier R x.val y.val ↔ W.appendLt d.val R x.val y.val)

def certificate (R a : ZFSet.{u}) :=
  (∃ d : W.X, W.atLevel a d.val ∧ W.supported R d.val) ∧
  ∀ i : W.X, i.val ∈ a → W.checksStep R i.val

theorem atLevel_iff (i : Ordinal.{u}) (d : ZFSet.{u}) :
    W.atLevel i.toZFSet d ↔ d = W.L i := by
  rw [atLevel,Ordinal.rank_toZFSet,and_iff_right (ZFSet.isOrdinal_toZFSet i)]

theorem supported_iff (hr : R ∈ W.X) {d : ZFSet.{u}} (hd : d ∈ W.X) :
    W.supported R d ↔ R ⊆ ZFSet.prod d d := by
  constructor
  · intro h z hz
    obtain ⟨x,y,hx,hy,t⟩ := h ⟨_,W.tr.mem_trans hz hr⟩ hz
    exact ZFSet.mem_prod.mpr ⟨_,hx,_,hy,t⟩
  · intro h z hz
    obtain ⟨x,hx,y,hy,t⟩ := ZFSet.mem_prod.mp (h hz)
    exact ⟨⟨_,W.tr.mem_trans hx hd⟩,⟨_,W.tr.mem_trans hy hd⟩,hx,hy,t⟩

theorem certificate_iff (hr : R ∈ W.X) (ha : a < W.κ.ord) :
    W.certificate R a.toZFSet ↔ R ⊆ ZFSet.prod (W.L a) (W.L a) ∧ W.law R a := by
  constructor
  · rintro ⟨⟨d,t,u⟩,h⟩
    rw [(W.atLevel_iff a _).mp t] at u
    refine ⟨(W.supported_iff hr (W.stage_mem ha)).mp u,?_⟩
    intro i hi x hx y hy
    have s := W.below_succ (hi.trans ha)
    obtain ⟨p,q,f,g,c⟩ := h ⟨_,W.index_mem (hi.trans ha)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    change W.atLevel (insert i.toZFSet i.toZFSet) q.val at g
    rw [← Ordinal.toZFSet_add_one] at g
    rw [(W.atLevel_iff _ _).mp f,(W.atLevel_iff _ _).mp g] at c
    exact c ⟨_,W.tr.mem_trans hx (W.stage_mem s)⟩ ⟨_,W.tr.mem_trans hy (W.stage_mem s)⟩ hx hy
  · rintro ⟨u,h⟩
    refine ⟨⟨⟨_,W.stage_mem ha⟩,(W.atLevel_iff _ _).mpr rfl,
      (W.supported_iff hr (W.stage_mem ha)).mpr u⟩,?_⟩
    intro j hj
    obtain ⟨i,hi,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
    rw [← e]
    refine ⟨⟨_,W.stage_mem (hi.trans ha)⟩,⟨_,W.stage_mem (W.below_succ (hi.trans ha))⟩,
      (W.atLevel_iff _ _).mpr rfl,?_,fun x y hx hy => h i hi x.val hx y.val hy⟩
    rw [← Ordinal.toZFSet_add_one]
    exact (W.atLevel_iff _ _).mpr rfl

theorem certificate_unique (hr : R ∈ W.X) (hs : S ∈ W.X) (ha : a < W.κ.ord)
    (r : W.certificate R a.toZFSet) (s : W.certificate S a.toZFSet) : R = S := by
  obtain ⟨ur,lr⟩ := (W.certificate_iff hr ha).mp r
  obtain ⟨us,ls⟩ := (W.certificate_iff hs ha).mp s
  have t := W.overlap ha.le lr ls
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (ur h)
    exact (t x hx y hy).mp h
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (us h)
    exact (t x hx y hy).mpr h

end World

namespace DP
variable {I : Type} {d R x y i : Fn.{u} I}

theorem atLevel (hi : DF i) (hd : DF d) :
    DP (I := I) (fun W v => W.atLevel (i W v) (d W v)) := by
  let f : Fin 2 → I ⊕ Fin 2 := ![.inr 1,.inr 0]
  apply DF.combine hi hd (fun W _ a b => W.atLevel a b)
    ((ordinalFormula.relabel (fun _ => .inr 0)) ⊓ levelFormula.{u}.relabel f)
  intro W v w
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
  have e : (Sum.elim v w) ∘ (fun _ : Fin 1 => Sum.inr 0) = Fin.cons (w 0) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  have g : (Sum.elim v w) ∘ f = ![w 1,w 0] := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩
  rw [e,g,realize_ordinalFormula W.A W.X W.tr]
  exact and_congr_right fun h => W.readLevel _ h _

theorem appendLt (hd : DF d) (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => W.appendLt (d W v) (R W v) (x W v) (y W v)) :=
  ((hx.mem hd).and ((hy.mem hd).neg.or (earlier hr hx hy))).or
    ((hx.mem hd).neg.and ((hy.mem hd).neg.and (newLt hd hr hx hy)))

theorem supported (hr : DF R) (hd : DF d) :
    DP (I := I) (fun W v => W.supported (R W v) (d W v)) := by
  have z := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have a := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := ((a.mem hd.up.up.up).and ((b.mem hd.up.up.up).and (z.eq (a.pair b)))).ex.ex
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((j.mem hr.up).imp t).all

theorem checksStep (hr : DF R) (hi : DF i) :
    DP (I := I) (fun W v => W.checksStep (R W v) (i W v)) := by
  have p := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have q := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have a := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have r := hr.up.up.up.up
  have t := (earlier r a b).iff (appendLt p.up.up r a b)
  have test := ((a.mem q.up.up).imp ((b.mem q.up.up).imp t)).all.all
  exact ((atLevel hi.up.up p).and ((atLevel (hi.ins hi).up.up q).and test)).ex.ex

theorem certificate (hr : DF R) (hi : DF i) :
    DP (I := I) (fun W v => W.certificate (R W v) (i W v)) := by
  have a := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((atLevel hi.up a).and (supported hr.up a)).ex.and
    ((a.mem hi.up).imp (checksStep hr.up a)).all

end DP

/-- Comparison certificate, with the proposed relation first, then height. -/
def cutFormula : language.Formula (Fin 2) :=
  (DP.certificate (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

theorem World.realize_cut (W : World.{u}) (R i : W.X) :
    cutFormula.{u}.Realize (Fin.cons R (Fin.cons i Fin.elim0)) ↔ W.certificate R.val i.val :=
  (DP.certificate (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W
    (Fin.cons R (Fin.cons i Fin.elim0))

end IU.CardinalFoundation.Relative.Internal

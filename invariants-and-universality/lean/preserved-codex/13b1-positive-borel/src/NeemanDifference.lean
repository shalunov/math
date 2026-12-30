import NeemanBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ f g l r D J y i : M.obj}

private def Distinguish (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ s, M.mem s X ∧ ∃ t, M.mem t X ∧ OrderedIn M X p s t ∧
  ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧ OrderedIn M X s f g ∧
  ∃ l, M.mem l X ∧ ∃ r, M.mem r X ∧ OrderedIn M X t l r ∧
  ∀ a, M.mem a X → ∀ b, M.mem b X → ∀ u, M.mem u X → ∀ v, M.mem v X →
    graphIn M X l i a → graphIn M X r i b → graphIn M X f a u → graphIn M X g b v →
    (M.mem y u ↔ M.mem y v) → u = v

private theorem distinguish_test (M : ZFCModel.{0}) : AdmittedTest M (Distinguish M) := by
  have a := graphIn_adm_wide M 14 8 4 10 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 14 3 4 11 (by decide) (by decide) (by decide)
  have u := graphIn_adm_wide M 14 6 10 12 (by decide) (by decide) (by decide)
  have v := graphIn_adm_wide M 14 7 11 13 (by decide) (by decide) (by decide)
  have k := (((((a.imp (b.imp (u.imp (v.imp (((member M 5 12).iff
    (member M 5 13)).imp (equal M 12 13)))))).all 13).all 12).all 11).all 10)
  have w := (((ordered_test M 1 8 3 (by decide) (by decide) (by decide)).and k).some 3).some 8
  have t := (((ordered_test M 0 6 7 (by decide) (by decide) (by decide)).and w).some 7).some 6
  exact (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and t).some 1).some 0

private theorem distinguish_iff (h : Local M Q)
    (fq : M.mem f Q) (gq : M.mem g Q) (lq : M.mem l Q) (rq : M.mem r Q) (iq : M.mem i Q) :
    Distinguish M Q (M.ordered (M.ordered f g) (M.ordered l r)) i y ↔
    ∀ a b u v, M.atPair l i a → M.atPair r i b → M.atPair f a u → M.atPair g b v →
      (M.mem y u ↔ M.mem y v) → u = v := by
  have s := h.ordered fq gq
  have t := h.ordered lq rq
  have p := h.ordered s t
  constructor
  · rintro ⟨_,sx,_,tx,o,_,fx,_,gx,fg,_,lx,_,rx,lr,k⟩ a b u v ia ib au bv
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans p sx tx).mp o)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans s fx gx).mp fg)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans t lx rx).mp lr)
    have aq := edge_mem h.trans lq ia
    have bq := edge_mem h.trans rq ib
    have uq := edge_mem h.trans fq au
    have vq := edge_mem h.trans gq bv
    exact k a aq b bq u uq v vq ((graphIn_iff h.trans lq iq aq).mpr ia)
      ((graphIn_iff h.trans rq iq bq).mpr ib) ((graphIn_iff h.trans fq aq uq).mpr au)
      ((graphIn_iff h.trans gq bq vq).mpr bv)
  intro k
  refine ⟨_,s,_,t,(ordered_in_iff h.trans p s t).mpr rfl,_,fq,_,gq,
    (ordered_in_iff h.trans s fq gq).mpr rfl,_,lq,_,rq,(ordered_in_iff h.trans t lq rq).mpr rfl,?_⟩
  intro a aq b bq u uq v vq ia ib au bv
  exact k a b u v ((graphIn_iff h.trans lq iq aq).mp ia) ((graphIn_iff h.trans rq iq bq).mp ib)
    ((graphIn_iff h.trans fq aq uq).mp au) ((graphIn_iff h.trans gq bq vq).mp bv)

theorem separating_function (h : Local M Q) (bounds : Bounds M Q)
    (kq : M.mem κ Q) (fq : M.mem f Q) (gq : M.mem g Q) (lq : M.mem l Q) (rq : M.mem r Q)
    (ml : M.Map l κ κ) (mr : M.Map r κ κ) (mf : M.Map f D Q) (mg : M.Map g J Q) :
    ∃ w, M.mem w Q ∧ M.Map w κ Q ∧ ∀ i, M.mem i κ → ∀ a b u v,
      M.atPair l i a → M.atPair r i b → M.atPair f a u → M.atPair g b v →
      (M.mem (M.app w i) u ↔ M.mem (M.app w i) v) → u = v := by
  obtain ⟨B,bq,pb,tb⟩ := bounds _ (h.pair fq gq)
  have fb := tb _ pb _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have gb := tb _ pb _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨w,wq,m,c⟩ := h.choice _ (distinguish_test M) _ kq _ bq _
    (h.ordered (h.ordered fq gq) (h.ordered lq rq)) (by
      intro i ik
      have d := fun y => (distinguish_iff (y := y) h fq gq lq rq (h.trans _ kq _ ik)).mpr
      let u := M.app f (M.app l i)
      let v := M.app g (M.app r i)
      have get (y) (yb : M.mem y B) (z : (M.mem y u ↔ M.mem y v) → u = v) :
          ∃ y, M.mem y B ∧ Distinguish M Q (M.ordered (M.ordered f g) (M.ordered l r)) i y := by
        refine ⟨y,yb,d y ?_⟩
        intro a b x t ia ib ax bt
        rw [←map_at ml ia] at ax
        rw [←map_at mr ib] at bt
        rw [←map_at mf ax,←map_at mg bt]; exact z
      by_cases dif : ∃ y, M.mem y B ∧ ¬(M.mem y u ↔ M.mem y v)
      · obtain ⟨y,yb,no⟩ := dif
        exact get y yb (fun z => (no z).elim)
      refine ⟨f,fb,d f ?_⟩
      intro a b x t ia ib ax bt _
      rw [←map_at ml ia] at ax
      rw [←map_at mr ib] at bt
      have xb := edge_mem tb fb ax
      have vb := edge_mem tb gb bt
      apply M.laws.ext
      intro z
      by_cases zb : M.mem z B
      · rw [←map_at mf ax,←map_at mg bt]
        exact Classical.byContradiction (fun n => dif ⟨z,zb,n⟩)
      exact ⟨fun zx => (zb (tb _ xb _ zx)).elim,fun zt => (zb (tb _ vb _ zt)).elim⟩)
  exact ⟨_,wq,⟨m.1,fun _ ik => ⟨h.trans _ bq _ (m.2 _ ik).1,(m.2 _ ik).2⟩⟩,
    fun _ ik => (distinguish_iff h fq gq lq rq (h.trans _ kq _ ik)).mp (c _ ik)⟩

end IU13B1.Neeman

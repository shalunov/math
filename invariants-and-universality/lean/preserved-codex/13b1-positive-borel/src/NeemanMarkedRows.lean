import NeemanIssuer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {P τ ρ φ u s t k : M.obj}

def mark (M : ZFCModel.{0}) (τ ρ φ u : M.obj) :=
  M.ordered (M.ordered τ (M.ordered ρ φ)) u

def Marked (M : ZFCModel.{0}) (τ ρ φ s t : M.obj) :=
  ∀ i x y, M.atPair s i x → M.atPair t i y →
    (x = ρ → y = φ) ∧ ∀ z, M.atPair τ x z → y = z

private def MarkIn (M : ZFCModel.{0}) (X p s t : M.obj) :=
  ∃ b, M.mem b X ∧ ∃ u, M.mem u X ∧ OrderedIn M X p b u ∧
  ∃ τ, M.mem τ X ∧ ∃ v, M.mem v X ∧ OrderedIn M X b τ v ∧
  ∃ ρ, M.mem ρ X ∧ ∃ φ, M.mem φ X ∧ OrderedIn M X v ρ φ ∧
  ∀ i, M.mem i X → ∀ x, M.mem x X → ∀ y, M.mem y X →
    graphIn M X s i x → graphIn M X t i y →
    (x = ρ → y = φ) ∧ ∀ z, M.mem z X → graphIn M X τ x z → y = z

private theorem mark_test (M : ZFCModel.{0}) : AdmittedTest M (MarkIn M) := by
  have a := graphIn_adm_wide M 13 4 9 10 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 13 5 9 11 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 13 3 10 12 (by decide) (by decide) (by decide)
  have r := ((equal M 10 7).imp (equal M 11 8)).and ((c.imp (equal M 11 12)).all 12)
  have k := (((a.imp (b.imp r)).all 11).all 10).all 9
  have v := (((ordered_test M 6 7 8 (by decide) (by decide) (by decide)).and k).some 8).some 7
  have w := (((ordered_test M 0 3 6 (by decide) (by decide) (by decide)).and v).some 6).some 3
  exact (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and w).some 1).some 0

theorem mark_mem (h : FiniteCore M P)
    (a : M.mem τ P) (b : M.mem ρ P) (c : M.mem φ P) (d : M.mem u P) :
    M.mem (mark M τ ρ φ u) P := h.ordered (h.ordered a (h.ordered b c)) d

private theorem mark_iff (h : FiniteCore M P)
    (a : M.mem τ P) (b : M.mem ρ P) (c : M.mem φ P) (d : M.mem u P)
    (sp : M.mem s P) (tp : M.mem t P) :
    MarkIn M P (mark M τ ρ φ u) s t ↔ Marked M τ ρ φ s t := by
  have q := h.ordered b c
  have l := h.ordered a q
  have p := h.ordered l d
  constructor
  · rintro ⟨_,lp,_,up,o,_,ap,_,qp,f,_,bp,_,cp,g,w⟩ i x y e r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans p lp up).mp o)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans l ap qp).mp f)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q bp cp).mp g)
    have ip := key_mem h.trans sp e
    have xp := edge_mem h.trans sp e
    have yp := edge_mem h.trans tp r
    obtain ⟨yes,more⟩ := w _ ip _ xp _ yp ((graphIn_iff h.trans sp ip xp).mpr e)
      ((graphIn_iff h.trans tp ip yp).mpr r)
    exact ⟨yes,fun z xz => more _ (edge_mem h.trans a xz)
      ((graphIn_iff h.trans a xp (edge_mem h.trans a xz)).mpr xz)⟩
  intro w
  refine ⟨_,l,_,d,(ordered_in_iff h.trans p l d).mpr rfl,
    _,a,_,q,(ordered_in_iff h.trans l a q).mpr rfl,_,b,_,c,(ordered_in_iff h.trans q b c).mpr rfl,?_⟩
  intro i ip x xp y yp e r
  obtain ⟨yes,more⟩ := w _ _ _ ((graphIn_iff h.trans sp ip xp).mp e) ((graphIn_iff h.trans tp ip yp).mp r)
  exact ⟨yes,fun _ zp xz => more _ ((graphIn_iff h.trans a xp zp).mp xz)⟩

theorem select_marked {U V : M.obj} (h : Fragment M P)
    (a : M.mem τ P) (b : M.mem ρ P) (c : M.mem φ P) (d : M.mem u P)
    (up : M.mem U P) (vp : M.mem V P) {w : Test M} (hw : AdmittedTest M w)
    (ok : ∀ s, M.mem s U → ∃ t, M.mem t V ∧ Marked M τ ρ φ s t ∧ w P (mark M τ ρ φ u) s t) :
    ∃ f, M.mem f P ∧ M.Map f U V ∧ ∀ s, M.mem s U →
      Marked M τ ρ φ s (M.app f s) ∧ w P (mark M τ ρ φ u) s (M.app f s) := by
  have both : AdmittedTest M (fun X p x y => MarkIn M X p x y ∧ w X p x y) := (mark_test M).and hw
  obtain ⟨f,fp,m,r⟩ := h.choice _ both _ up _ vp _ (mark_mem h.toFiniteCore a b c d) (by
    intro x xu
    obtain ⟨y,yv,v,z⟩ := ok x xu
    exact ⟨_,yv,(mark_iff h.toFiniteCore a b c d (h.trans _ up _ xu) (h.trans _ vp _ yv)).mpr v,z⟩)
  refine ⟨_,fp,m,fun x xu => ⟨?_,(r x xu).2⟩⟩
  exact (mark_iff h.toFiniteCore a b c d (h.trans _ up _ xu)
    (h.trans _ vp _ (m.2 x xu).1)).mp (r x xu).1

end IU13B1.Neeman

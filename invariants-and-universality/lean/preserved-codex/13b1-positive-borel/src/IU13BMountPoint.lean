import IU13BMountEvaluation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {P S F L X : M.obj}

private def Point (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ F, M.mem F X ∧ ∃ L, M.mem L X ∧ OrderedIn M X p F L ∧
    ∃ f, M.mem f X ∧ ∃ a, M.mem a X ∧ graphIn M X F i f ∧ graphIn M X L i a ∧ graphIn M X f a y

private theorem point_test (M : ZFCModel.{0}) : AdmittedTest M (Point M) := by
  have g := (graphIn_adm M 1 4 7 (by decide) (by decide) (by decide)).and
    (graphIn_adm M 6 7 5 (by decide) (by decide) (by decide))
  have h := (((graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).and g).some 7).some 6
  exact (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and h).some 1).some 0

theorem row_from_values (h : Fragment M P) (b : Bounds M P)
    (fp : M.mem F P) (lp : M.mem L P) (s : M.Map S M.omega P)
    (evs : ∀ i, M.mem i M.omega → ∃ f a, M.atPair F i f ∧ M.atPair L i a ∧ M.atPair f a (M.app S i))
    (single : ∀ i, M.mem i M.omega → ∀ f a y, M.atPair F i f → M.atPair L i a → M.atPair f a y →
      M.app S i = y) : M.mem S P := by
  obtain ⟨B,bp,fb,t⟩ := b _ fp
  have k := h.ordered fp lp
  obtain ⟨z,zp,m,e⟩ := h.choice _ (point_test M) _ h.nat _ bp _ k (by
    intro i iw
    obtain ⟨f,a,mf,ma,v⟩ := evs _ iw
    have fq := edge_mem h.trans fp mf
    have aq := edge_mem h.trans lp ma
    have ip := h.trans _ h.nat _ iw
    exact ⟨_,edge_mem t (edge_mem t fb mf) v,
      _,fp,_,lp,(ordered_in_iff h.trans k fp lp).mpr rfl,_,fq,_,aq,
      (graphIn_iff h.trans fp ip fq).mpr mf,(graphIn_iff h.trans lp ip aq).mpr ma,
      (graphIn_iff h.trans fq aq (s.2 _ iw).1).mpr v⟩)
  have m' : M.Map z M.omega P := ⟨m.1,fun _ iw => ⟨h.trans _ bp _ (m.2 _ iw).1,(m.2 _ iw).2⟩⟩
  have eq : S = z := by
    apply IU13B.ModelBT.Wadge.map_eq s m'
    intro i iw
    obtain ⟨_,q,_,r,t',f,fp',a,ap',u,v,w⟩ := e _ iw
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans k q r).mp t')
    have ip := h.trans _ h.nat _ iw
    exact single i iw f a _ ((graphIn_iff h.trans fp ip fp').mp u)
      ((graphIn_iff h.trans lp ip ap').mp v) ((graphIn_iff h.trans fp' ap' (m'.2 _ iw).1).mp w)
  exact eq.symm ▸ zp
end IU13B1.Neeman

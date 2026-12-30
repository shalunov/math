import IU13BMountPartial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

def NoCofinalMap (M : ZFCModel.{0}) (Y V α : M.obj) :=
  ∀ f, M.mem f Y → M.Map f V α →
    ¬ ∀ x, M.mem x α → ∃ i, M.mem i V ∧ (x = M.app f i ∨ M.mem x (M.app f i))

def BindsRank (M : ZFCModel.{0}) : Test M := fun X p i y =>
  ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ OrderedIn M X p u v ∧
    ∀ x, M.mem x X → graphIn M X u i x →
      ∃ C, M.mem C X ∧ graphIn M X v y C ∧ M.mem x C

theorem binds_rank_adm (M : ZFCModel.{0}) : AdmittedTest M (BindsRank M) :=
  (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and
    (((graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).imp
      (((graphIn_adm M 1 5 7 (by decide) (by decide) (by decide)).and
        (member M 6 7)).some 7)).all 6)).some 1 |>.some 0)

theorem RegularCut.partial_bound (c : RegularCut M Y α H J)
    (w : M.mem M.omega α) (small : NoCofinalMap M Y V α)
    (y : Local M Y) (vy : M.mem V Y) (iy : M.mem I Y)
    (rel : ∀ x z, M.atPair I x z → M.mem x V ∧ M.mem z J ∧ M.app G x = z) :
    ∃ a, M.mem a α ∧ ∃ C, M.atPair H a C ∧ ∀ x z, M.atPair I x z → M.mem z C := by
  have p := y.ordered iy c.hist.book
  have pick i (iv : M.mem i V) :
      ∃ a, M.mem a α ∧ BindsRank M Y (M.ordered I H) i a := by
    have ix := y.trans _ vy _ iv
    by_cases e : ∃ z, M.atPair I i z
    · obtain ⟨z,g⟩ := e
      have j := (rel _ _ g).2.1
      obtain ⟨a,ha,C,t,zc,_⟩ := c.common_level j j
      have ay := y.trans _ c.hist.height _ ha
      have cy := edge_mem y.trans c.hist.book t
      refine ⟨_,ha,_,iy,_,c.hist.book,(ordered_in_iff y.trans p iy c.hist.book).mpr rfl,?_⟩
      intro z' u v
      have g' := (graphIn_iff y.trans iy ix u).mp v
      have eq := (rel _ _ g).2.2.symm.trans (rel _ _ g').2.2
      exact ⟨_,cy,(graphIn_iff y.trans c.hist.book ay cy).mpr t,eq ▸ zc⟩
    exact ⟨_,w,_,iy,_,c.hist.book,(ordered_in_iff y.trans p iy c.hist.book).mpr rfl,
      fun z u v => (e ⟨z,(graphIn_iff y.trans iy ix u).mp v⟩).elim⟩
  obtain ⟨f,fy,m,b⟩ := y.choice _ (binds_rank_adm M) _ vy _ c.hist.height _ p pick
  obtain ⟨a,ha⟩ := not_forall.mp (small _ fy m)
  obtain ⟨aα,bound⟩ := Classical.not_imp.mp ha
  obtain ⟨C,t⟩ := c.hist.exists_at (below_top aα)
  refine ⟨a,aα,C,t,?_⟩
  intro x z g
  have xv := (rel _ _ g).1
  have fx := (m.2 _ xv).1
  have lt : M.mem (M.app f x) a := by
    rcases c.hist.ord.2.2 _ _ aα fx with q|q|q
    · exact (bound ⟨_,xv,.inl q⟩).elim
    · exact (bound ⟨_,xv,.inr q⟩).elim
    exact q
  obtain ⟨_,u,_,v,k,d⟩ := b _ xv
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff y.trans p u v).mp k)
  have zy := edge_mem y.trans iy g
  obtain ⟨B,by',q,r⟩ := d z zy ((graphIn_iff y.trans iy (y.trans _ vy _ xv) zy).mpr g)
  have g' := (graphIn_iff y.trans c.hist.book (y.trans _ c.hist.height _ fx) by').mp q
  exact (c.hist.below (below_top aα) t lt g').2 _ r
end IU13B1.Neeman

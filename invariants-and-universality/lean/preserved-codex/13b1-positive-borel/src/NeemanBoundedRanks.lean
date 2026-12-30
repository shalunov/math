import NeemanLocalChoice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P j n W t θ H A B D R p F φ e f s G a b i y : M.obj}

def Runs (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ OrderedIn M X p u v ∧
    ∃ x, M.mem x X ∧ graphIn M X u i x ∧ graphIn M X v x y

theorem run_test (M : ZFCModel.{0}) : AdmittedTest M (Runs M) :=
  (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and
    (((graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).and
      (graphIn_adm M 1 6 5 (by decide) (by decide) (by decide))).some 6)).some 1 |>.some 0)

def Sees (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ OrderedIn M X p u v ∧
    ∃ x, M.mem x X ∧ graphIn M X u i x ∧
    ∃ C, M.mem C X ∧ graphIn M X v y C ∧ M.mem x C

theorem sees_test (M : ZFCModel.{0}) : AdmittedTest M (Sees M) :=
  (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and
    (((graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).and
      (((graphIn_adm M 1 5 7 (by decide) (by decide) (by decide)).and
        (member M 6 7)).some 7)).some 6)).some 1 |>.some 0)

structure Fragment (M : ZFCModel.{0}) (X : M.obj) : Prop extends Stocks M X where
  choice : LocalChoice M X

theorem rank_fragment (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (w : M.mem M.omega (M.app H θ)) : Fragment M (M.app H θ) :=
  ⟨rank_stocks o lim h w,rank_choice o lim h⟩

namespace Fragment
variable (h : Fragment M X)
include h

theorem up (el : Elementary M X P j) (tp : M.isTrans P) : Fragment M P :=
  ⟨h.toStocks.up el tp,(choice_transfer el h.trans tp h.nat).mp h.choice⟩

theorem down (el : Elementary M P X j) (tp : M.isTrans P) (op : M.mem M.omega P) :
    Fragment M P :=
  ⟨h.toStocks.down el tp op,(choice_transfer el tp h.trans op).mpr h.choice⟩

theorem compose (d : M.mem D X) (a : M.mem A X) (b : M.mem B X)
    (u : M.mem e X) (v : M.mem f X) (me : M.Map e D A) (mf : M.Map f A B) :
    ∃ g, M.mem g X ∧ M.Map g D B ∧ ∀ i, M.mem i D → M.app g i = M.app f (M.app e i) := by
  have q := h.ordered u v
  obtain ⟨g,gx,mg,r⟩ := h.choice _ (run_test M) _ d _ b _ q (by
    intro z dz
    have t := me.2 _ dz
    have w := mf.2 _ t.1
    have x := h.trans _ a _ t.1
    exact ⟨_,w.1,e,u,f,v,(ordered_in_iff h.trans q u v).mpr rfl,_,x,
      (graphIn_iff h.trans u (h.trans _ d _ dz) x).mpr t.2,
      (graphIn_iff h.trans v x (h.trans _ b _ w.1)).mpr w.2⟩)
  refine ⟨g,gx,mg,fun z dz => ?_⟩
  obtain ⟨_,u',_,v',eq,x,xx,t,w⟩ := r z dz
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q u' v').mp eq)
  rw [map_at me ((graphIn_iff h.trans u (h.trans _ d _ dz) xx).mp t)]
  exact (map_at mf ((graphIn_iff h.trans v xx (h.trans _ b _ (mg.2 _ dz).1)).mp w)).symm

theorem restrict (d : M.mem D X) (b : M.mem B X) (u : M.mem f X)
    (mf : M.Map f A W) (da : M.sub D A) (into : ∀ x, M.mem x D → M.mem (M.app f x) B) :
    ∃ g, M.mem g X ∧ M.Map g D B ∧ M.sub g f ∧ ∀ i, M.mem i D → M.app g i = M.app f i := by
  have admiss : AdmittedTest M (graphIn M) :=
    graphIn_adm M 2 4 5 (by decide) (by decide) (by decide)
  obtain ⟨g,gx,mg,r⟩ := h.choice _ admiss _ d _ b _ u (by
    intro x dx
    exact ⟨_,into _ dx,(graphIn_iff h.trans u (h.trans _ d _ dx)
      (h.trans _ b _ (into _ dx))).mpr (mf.2 _ (da _ dx)).2⟩)
  have sub : M.sub g f := by
    intro z hz
    obtain ⟨x,dx,rfl⟩ := mg.1 _ hz
    exact (graphIn_iff h.trans u (h.trans _ d _ dx)
      (h.trans _ b _ (mg.2 _ dx).1)).mp (r _ dx)
  exact ⟨g,gx,mg,sub,fun _ dx => (map_at mf (sub _ (mg.2 _ dx).2)).symm⟩

end Fragment

def NoOmegaCofinal (M : ZFCModel.{0}) (X φ : M.obj) :=
  ∀ f, M.mem f X → M.Map f M.omega φ →
    ¬ ∀ x, M.mem x φ → ∃ i, M.mem i M.omega ∧ (x = M.app f i ∨ M.mem x (M.app f i))

theorem small_range (h : Fragment M X) (o : M.Ordinal φ) (p : M.mem φ X)
    (r : NoOmegaCofinal M X φ) (d : M.mem D X) (u : M.mem e X) (me : M.Map e M.omega D)
    (onto : M.Onto e M.omega D) (v : M.mem f X) (mf : M.Map f D φ) :
    ∃ b, M.mem b φ ∧ ∀ i, M.mem i D → M.mem (M.app f i) b := by
  obtain ⟨g,gx,m,ev⟩ := h.compose h.nat d p u v me mf
  by_contra bad
  apply r g gx m
  intro x xp
  by_contra w
  apply bad
  refine ⟨x,xp,fun z dz => ?_⟩
  obtain ⟨i,iw,rfl⟩ := onto _ dz
  rw [←ev _ iw]
  rcases o.2.2 _ _ xp (m.2 _ iw).1 with q|q|q
  · exact (w ⟨i,iw,.inl q⟩).elim
  · exact (w ⟨i,iw,.inr q⟩).elim
  exact q

end IU13B1.Neeman

import NeemanLowGraph

/-! Countable transitive objects and their actual enumerations survive
the issuing regular rank cut. This is a theorem in a transitive fragment,
not an assertion that this fragment satisfies the ZFC schemes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X φ F B A D e x f : M.obj}

theorem Fragment.identity (h : Fragment M X) (d : M.mem D X) :
    ∃ e, M.mem e X ∧ M.Map e D D ∧ M.Onto e D D := by
  have a : AdmittedTest M (fun _ _ i y => i = y) := equal M 4 5
  obtain ⟨g,gx,m,r⟩ := h.choice _ a _ d _ d _ d (fun i di => ⟨i,di,rfl⟩)
  exact ⟨g,gx,m,fun i di => ⟨i,di,(r i di).symm⟩⟩

def Keep (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ OrderedIn M X p u v ∧
    ∀ x, M.mem x X → graphIn M X u i x → M.mem x v → x = y

theorem keep_test (M : ZFCModel.{0}) : AdmittedTest M (Keep M) :=
  (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and
    (((graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).imp
      ((member M 6 1).imp (equal M 6 5))).all 6)).some 1 |>.some 0)

namespace RegularCut
variable (r : RegularCut M X φ F B)
include r

theorem ordinals : M.sub φ B := by
  obtain ⟨T,t⟩ := M.cut (M.succ φ) (M.env F) (fun s =>
    ∃ C, M.atPair (s 1) (s 0) C ∧ ¬ M.sub (s 0) C) (by sets16410)
  change ∀ i, M.mem i T ↔ M.mem i (M.succ φ) ∧ ∃ C, M.atPair F i C ∧ ¬ M.sub i C at t
  by_contra bad
  obtain ⟨i,it,l⟩ := M.laws.foundation T
    (nonempty_set ((t _).mpr ⟨at_top _ _,_,r.top,bad⟩))
  obtain ⟨hi,C,c,no⟩ := (t _).mp it
  apply no
  intro j ji
  have jφ := below_le r.hist.ord hi ji
  obtain ⟨J,p⟩ := r.hist.exists_at (below_top jφ)
  refine (r.hist.read hi c (r.hist.trans _ r.hist.height _ jφ)).mpr ⟨_,ji,_,p,?_⟩
  by_contra b
  exact l _ ji ((t _).mpr ⟨below_top jφ,_,p,b⟩)

theorem small (h : Fragment M X) (w : M.mem M.omega φ) (dx : M.mem D X)
    (ex : M.mem e X) (me : M.Map e M.omega D) (onto : M.Onto e M.omega D)
    (xx : M.mem x X) (xd : M.sub x D) (xb : M.sub x B) : M.mem x B := by
  have q := h.ordered ex xx
  obtain ⟨g,gx,m,ev⟩ := h.choice _ (keep_test M) _ h.nat _ r.inner _ q (by
    intro i iw
    have good y (yb : M.mem y B) (v : M.mem (M.app e i) x → M.app e i = y) :
        ∃ z, M.mem z B ∧ Keep M X (M.ordered e x) i z := by
      refine ⟨_,yb,_,ex,_,xx,(ordered_in_iff h.trans q ex xx).mpr rfl,fun t tx a => ?_⟩
      rw [←map_at me ((graphIn_iff h.trans ex (h.trans _ h.nat _ iw) tx).mp a)]
      exact v
    by_cases p : M.mem (M.app e i) x
    · exact good _ (xb _ p) (fun _ => rfl)
    exact good _ (r.ordinals _ w) (fun z => (p z).elim))
  obtain ⟨j,jx,jm,jo⟩ := h.identity h.nat
  obtain ⟨a,ha,A,t,s⟩ := r.bound h h.nat jx jm jo gx m
  refine (r.hist.read (at_top _ _) r.top xx).mpr ⟨_,ha,_,t,fun z zx => ?_⟩
  obtain ⟨i,iw,rfl⟩ := onto _ (xd _ zx)
  obtain ⟨_,u,_,v,eq,b⟩ := ev _ iw
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q u v).mp eq)
  have tx := h.trans _ dx _ (me.2 _ iw).1
  rw [b _ tx ((graphIn_iff h.trans ex (h.trans _ h.nat _ iw) tx).mpr (me.2 _ iw).2) zx]
  exact s _ iw

theorem source (h : Fragment M X) (w : M.mem M.omega φ) (dx : M.mem D X)
    (ex : M.mem e X) (me : M.Map e M.omega D) (onto : M.Onto e M.omega D)
    (tr : M.isTrans D) : M.mem D B ∧ M.mem e B := by
  have sub : M.sub D B := by
    intro x xd
    by_contra bad
    obtain ⟨T,t⟩ := M.cut D (M.env B) (fun s => ¬ M.mem (s 0) (s 1)) (by sets16410)
    change ∀ i, M.mem i T ↔ M.mem i D ∧ ¬ M.mem i B at t
    obtain ⟨z,zt,l⟩ := M.laws.foundation T (nonempty_set ((t _).mpr ⟨xd,bad⟩))
    obtain ⟨zd,nb⟩ := (t _).mp zt
    refine nb (r.small h w dx ex me onto (h.trans _ dx _ zd) (tr _ zd) ?_)
    intro i iz
    by_contra n
    exact l _ iz ((t _).mpr ⟨tr _ zd _ iz,n⟩)
  obtain ⟨j,jx,jm,jo⟩ := h.identity h.nat
  exact ⟨r.small h w dx ex me onto dx (fun _ z => z) sub,
    r.graph h (r.ordinals _ w) jx jm jo ex
      ⟨me.1,fun _ z => ⟨sub _ (me.2 _ z).1,(me.2 _ z).2⟩⟩⟩

end RegularCut
end IU13B1.Neeman

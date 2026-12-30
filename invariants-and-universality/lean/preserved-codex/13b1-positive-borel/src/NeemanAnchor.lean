import NeemanCountableSource
import RelayLeastClosedNative
import IU13BLRestrict

/-! Exact issuer-side graph and the corresponding restriction in the
shifted rank. The incoming elementarity is the least-family version. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Y P N φ F B A D e x f σ j ρ z H α : M.obj}

theorem local_onto (h : Fragment M X) (ax : M.mem A X) (dx : M.mem D X)
    (da : M.sub D A) (ne : M.mem z D) (ex : M.mem e X)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A) :
    ∃ g, M.mem g X ∧ M.Map g M.omega D ∧ M.Onto g M.omega D := by
  have q := h.ordered ex dx
  obtain ⟨g,gx,m,ev⟩ := h.choice _ (keep_test M) _ h.nat _ dx _ q (by
    intro i iw
    have good y (yd : M.mem y D) (v : M.mem (M.app e i) D → M.app e i = y) :
        ∃ t, M.mem t D ∧ Keep M X (M.ordered e D) i t := by
      refine ⟨_,yd,_,ex,_,dx,(ordered_in_iff h.trans q ex dx).mpr rfl,fun t tx a => ?_⟩
      rw [←map_at me ((graphIn_iff h.trans ex (h.trans _ h.nat _ iw) tx).mp a)]
      exact v
    by_cases p : M.mem (M.app e i) D
    · exact good _ p (fun _ => rfl)
    exact good _ ne (fun b => (p b).elim))
  refine ⟨g,gx,m,fun t td => ?_⟩
  obtain ⟨i,iw,rfl⟩ := onto _ (da _ td)
  obtain ⟨_,u,_,v,eq,b⟩ := ev _ iw
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q u v).mp eq)
  have tx := h.trans _ ax _ (me.2 _ iw).1
  exact ⟨i,iw,(b _ tx ((graphIn_iff h.trans ex (h.trans _ h.nat _ iw) tx).mpr
    (me.2 _ iw).2) td).symm⟩

/-- A single internal enumeration of the next source in the issuing
model suffices. Both it and the exact earlier trace descend below φ. -/
theorem issuer_anchor (h : Fragment M X) (r : RegularCut M X φ F B)
    (w : M.mem M.omega φ) (ax : M.mem A X) (ex : M.mem e X)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A) (tr : M.isTrans A)
    (da : M.mem D A) (ne : M.mem z D)
    (el : Elementary M Y X σ) (ty : M.isTrans Y) (dy : M.mem D Y)
    (sx : M.mem σ X) (image : M.app σ D = B) :
    M.mem A B ∧ M.mem e B ∧ ∃ τ, M.mem τ B ∧ M.Map τ D B ∧
      M.sub τ σ ∧ ∀ i, M.mem i D → M.app τ i = M.app σ i := by
  obtain ⟨ab,eb⟩ := r.source h w ax ex me onto tr
  have dx := h.trans _ ax _ da
  have db := r.hist.transitive (at_top _ _) r.top _ ab _ da
  obtain ⟨g,gx,m,o⟩ := local_onto h ax dx (tr _ da) ne ex me onto
  obtain ⟨τ,tx,mt,s,t⟩ := h.restrict dx r.inner sx el.1 (ty _ dy) (by
    intro i di
    rw [←image]
    exact (el.mem_iff (ty _ dy _ di) dy).mpr di)
  exact ⟨ab,eb,τ,r.graph h db gx m o tx mt,mt,s,t⟩

theorem truth_of_elementary (el : Elementary M N P j) : Lift.TruthAlgebra M N P j := by
  refine ⟨el.1,el.2.1,fun n nw U V u v => ?_⟩
  obtain ⟨H,c,t⟩ := actual_least_closed_family u v
  exact ⟨H,c,fun D E p => el.2.2 _ nw _ _ u v D E ((t _ _).mp p)⟩

theorem shifted_restriction (src : History M N α H)
    (ha : M.atPair H α A) (sx : M.mem (M.succ α) N)
    (el : Elementary M N P j) (tp : M.isTrans P) :
    History M P (M.app j α) (M.app j H) ∧
    M.atPair (M.app j H) (M.app j α) (M.app j A) ∧
    M.mem (M.app j A) P ∧ M.isTrans (M.app j A) ∧
    ∃ k, Elementary M A (M.app j A) k ∧ ∀ x, M.mem x A → M.app k x = M.app j x := by
  have ax := edge_mem src.trans src.book ha
  exact ⟨src.shift el tp sx,el.atPair src.trans tp src.book ha,(el.1.2 _ ax).1,
    el.map_trans tp ax (src.transitive (at_top _ _) ha),
    (truth_of_elementary el).restrict src.trans tp ax⟩

end IU13B1.Neeman

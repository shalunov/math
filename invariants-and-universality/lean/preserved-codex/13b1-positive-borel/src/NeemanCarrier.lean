import NeemanRepresentatives

/-! Collapse the actual membership tests. This is on the predecessor's
own representatives before any quotient. Equality of representatives
modulo the extender is treated separately from the recursion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F T R P G X K U : M.obj}

theorem stock_wf (t : Terms M Q κ Λ E T) (cc : PairFiber M κ Λ F)
    (r : M.Rel T T R (fun p q => ShortExtenderRead M F p q false)) :
    InternallyWellFounded M T R := by
  by_contra bad
  obtain ⟨B,s,sub,m,d⟩ := internal_descending_sequence bad
  have m' : M.Map s M.omega T := ⟨m.1,fun _ w => ⟨sub _ (m.2 _ w).1,(m.2 _ w).2⟩⟩
  obtain ⟨f,l,C,S,mf,ml,ms,test⟩ := actual_test_sequence (F := F) t m'
    (fun _ w => (r.2 _ _ (m'.2 _ (M.laws.infinity.1.2 _ w)).1 (m'.2 _ w).1).mp (d _ w))
  obtain ⟨v,mv,k⟩ := cc l C S ml ms (fun _ w => (test _ w).2.2)
  have pair (i) (iw : M.mem i M.omega) :
      ∃ x y, M.atPair (M.app f (M.succ i)) (M.app v (M.succ i)) x ∧
        M.atPair (M.app f i) (M.app v i) y ∧ M.mem x y := by
    obtain ⟨_,_,x,y,p,q,e,u⟩ := ((test _ iw).2.1 _).mp (k _ iw)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨_,_,p,q,u⟩
  obtain ⟨Z,z⟩ := M.relate M.omega Q (push f (M.env v))
    (fun q => ∃ g a, M.atPair (q 2) (q 0) g ∧ M.atPair (q 3) (q 0) a ∧ M.atPair g a (q 1))
    (by sets16410)
  change M.Rel M.omega Q Z (fun i y => ∃ g a, M.atPair f i g ∧ M.atPair v i a ∧ M.atPair g a y) at z
  obtain ⟨u,mu,ev⟩ := select z (by
    intro i iw
    obtain ⟨_,_,_,p,_⟩ := pair _ iw
    obtain ⟨_,_,a⟩ := (test _ iw).1
    exact ⟨_,(pair_domain a.map p).2,_,_,(mf.2 _ iw).2,(mv.2 _ iw).2,p⟩)
  have read i (iw : M.mem i M.omega) y (a : M.atPair (M.app f i) (M.app v i) y) :
      M.app u i = y := by
    obtain ⟨_,_,b,c,g⟩ := ev _ iw
    rw [←map_at mf b,←map_at mv c] at g
    obtain ⟨_,_,l⟩ := (test _ iw).1
    exact (map_at l.map g).symm.trans (map_at l.map a)
  apply model_no_membership_descent mu
  intro i iw
  obtain ⟨x,y,p,q,a⟩ := pair _ iw
  rw [read _ (M.laws.infinity.1.2 _ iw) _ p,read _ iw _ q]
  exact a

structure Carrier (M : ZFCModel.{0}) (Q κ Λ E F T R P G : M.obj) : Prop where
  terms : Terms M Q κ Λ E T
  reads : M.Rel T T R (fun p q => ShortExtenderRead M F p q false)
  founded : InternallyWellFounded M T R
  collapse : CollapseCode M T R T P G
  onto : M.Onto G T P

theorem actual_carrier (Q E : M.obj) (cc : PairFiber M κ Λ F) :
    ∃ T R P G, Carrier M Q κ Λ E F T R P G := by
  obtain ⟨T,t⟩ := terms M Q κ Λ E
  obtain ⟨R,r⟩ := actual_short_test_graph (P := T) (E₂ := F) false
  have wf := stock_wf t cc r
  obtain ⟨P,G,c,o⟩ := actual_internal_collapse_total wf
  exact ⟨T,R,P,G,t,r,wf,c,o⟩

namespace Carrier
variable (c : Carrier M Q κ Λ E F T R P G)
include c

theorem map : M.Map G T P := c.collapse.2.1.map

theorem read {p y : M.obj} (pt : M.mem p T) :
    M.mem y (M.app G p) ↔ ∃ q, M.mem q T ∧ ShortExtenderRead M F q p false ∧ M.app G q = y := by
  rw [c.collapse.2.2.2 _ _ (c.map.2 _ pt).2]
  exact exists_congr fun _ => and_congr_right fun qt => and_congr
    (c.reads.2 _ _ qt pt) ⟨map_at c.map,fun h => h ▸ (c.map.2 _ qt).2⟩

theorem trans : M.isTrans P := by
  intro x xp y yx
  obtain ⟨p,pt,rfl⟩ := c.onto _ xp
  obtain ⟨q,qt,_,rfl⟩ := (c.read pt).mp yx
  exact (c.map.2 _ qt).1

theorem unique (g : M.Map K T X) (o : M.Onto K T X)
    (e : ∀ p, M.mem p T → ∀ y, M.mem y (M.app K p) ↔
      ∃ q, M.mem q T ∧ ShortExtenderRead M F q p false ∧ M.app K q = y) :
    G = K ∧ P = X := by
  have eq p (pt : M.mem p T) : M.app G p = M.app K p := by
    by_contra bad
    obtain ⟨D,d⟩ := M.cut T (push G (M.env K))
      (fun v => ∃ x y, M.atPair (v 1) (v 0) x ∧ M.atPair (v 2) (v 0) y ∧ x ≠ y) (by sets16410)
    change ∀ p, M.mem p D ↔ M.mem p T ∧ ∃ x y, M.atPair G p x ∧ M.atPair K p y ∧ x ≠ y at d
    have mk t (u : M.mem t T) (v : M.app G t ≠ M.app K t) : M.mem t D :=
      (d _).mpr ⟨u,_,_,(c.map.2 _ u).2,(g.2 _ u).2,v⟩
    obtain ⟨t,td,l⟩ := c.founded _ (fun _ u => ((d _).mp u).1) ⟨_,mk _ pt bad⟩
    obtain ⟨tt,_,_,a,b,n⟩ := (d _).mp td
    rw [←map_at c.map a,←map_at g b] at n
    apply n
    apply M.laws.ext
    intro y
    rw [c.read tt,e _ tt]
    refine exists_congr fun q => and_congr_right fun qt => and_congr_right fun hit => ?_
    have same : M.app G q = M.app K q := by
      by_contra no
      exact l q (mk q qt no) ((c.reads.2 _ _ qt tt).mpr hit)
    rw [same]
  have px : P = X := by
    apply M.laws.ext
    intro x
    constructor
    · intro hx
      obtain ⟨p,pt,rfl⟩ := c.onto _ hx
      rw [eq _ pt]
      exact (g.2 _ pt).1
    intro hx
    obtain ⟨p,pt,rfl⟩ := o _ hx
    rw [←eq _ pt]
    exact (c.map.2 _ pt).1
  subst X
  exact ⟨IU13B.ModelBT.Wadge.map_eq c.map g eq,rfl⟩

end Carrier
end IU13B1.Neeman

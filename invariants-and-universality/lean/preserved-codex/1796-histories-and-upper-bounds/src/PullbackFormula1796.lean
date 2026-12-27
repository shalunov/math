import BasicDiagrams1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A N w V F C D E W b x Y : M.obj}

def Realizes (M : ZFCModel.{0}) (w x Y : M.obj) :=
  ∀ z i a b, M.atPair w z i → M.atPair x i a → M.atPair Y z b → a = b

def Decodes (M : ZFCModel.{0}) (V W w E D : M.obj) :=
  ∀ x Y, M.mem x V → M.mem Y W → Realizes M w x Y → (M.mem x E ↔ M.mem Y D)

theorem realize_slots (mw : M.Map w A M.omega) (mx : M.Map x M.omega X) (N : M.obj) :
    ∃ Y, M.Map Y N X ∧ Realizes M w x Y := by
  obtain ⟨T,t⟩ := M.relate N X (push w (M.env x))
    (fun s => ∀ i, M.atPair (s 2) (s 0) i → M.atPair (s 3) i (s 1)) (by sets16410)
  change M.Rel N X T (fun z b => ∀ i, M.atPair w z i → M.atPair x i b) at t
  obtain ⟨Y,m,u⟩ := ZFCModel.select t (fun z _ => by
    by_cases h : M.mem z A
    · refine ⟨_,(mx.2 _ (mw.2 _ h).1).1,?_⟩
      intro i p
      rw [← map_at mw p]
      exact (mx.2 _ (mw.2 _ h).1).2
    · exact ⟨_,(mx.2 _ M.laws.infinity.1.1).1,
        fun _ p => (h (pair_domain mw p).1).elim⟩)
  refine ⟨Y,m,?_⟩
  intro z i a b p q r
  have s := u _ (pair_domain m r).1 i p
  exact (map_at mx q).symm.trans ((map_at mx s).trans (map_at m r))

theorem pullback (cal : Calculus M X V F) (hc : M.mem C F)
    (mw : M.Map w A M.omega) (mb : M.Map b M.omega A) :
    ∃ E, M.mem E F ∧ ∀ x, M.mem x V → (M.mem x E ↔
      ∃ y, M.mem y C ∧ ∀ j, M.mem j M.omega →
        M.app y j = M.app x (M.app w (M.app b j))) := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (push b (M.env w))
    (fun s => ∃ z, M.atPair (s 2) (s 1) z ∧ M.atPair (s 3) z (s 0)) (by sets16410)
  change M.Rel M.omega M.omega L (fun i j => ∃ z, M.atPair b j z ∧ M.atPair w z i) at l
  obtain ⟨E,e,p⟩ := cal.join cal.top hc (L := L) l.1 (no_links M)
  refine ⟨E,e,fun x hx => (p _).trans ?_⟩
  have mx := (cal.space _).mp hx
  constructor
  · rintro ⟨_,y,hy,d,_⟩
    have my' := cal.semantics _ hc _ hy
    refine ⟨y,hy,fun j hj => ?_⟩
    have a := mw.2 _ (mb.2 _ hj).1
    exact (d _ _ _ _ ((l.2 _ _ a.1 hj).mpr ⟨_,(mb.2 _ hj).2,a.2⟩)
      (mx.2 _ a.1).2 (my'.2 _ hj).2).symm
  · rintro ⟨y,hy,d⟩
    refine ⟨hx,y,hy,?_,empty_match _ _ _⟩
    intro i j a u g t v
    obtain ⟨_,hj,z,m,n⟩ := (domain_rel l _ _).mp g
    have eq := d j hj
    rw [map_at mb m,map_at mw n,map_at mx t,map_at (cal.semantics _ hc _ hy) v] at eq
    exact eq.symm

theorem pull_decode (cal : Calculus M X V F) (hc : M.mem C F)
    (mw : M.Map w A M.omega) (mb : M.Map b M.omega A)
    (s : M.sub A N) (space : ∀ u, M.mem u W ↔ M.Map u N X)
    (p : ∀ x, M.mem x V → (M.mem x E ↔ ∃ y, M.mem y C ∧
      ∀ j, M.mem j M.omega → M.app y j = M.app x (M.app w (M.app b j))))
    (d : ∀ Y, M.mem Y D ↔ M.mem Y W ∧ Holds M Y b C) :
    Decodes M V W w E D := by
  intro x Y hx hy hit
  have m := (space _).mp hy
  have mx := (cal.space _).mp hx
  have e (j) (hj : M.mem j M.omega) :
      M.app x (M.app w (M.app b j)) = M.app Y (M.app b j) := by
    have a := mw.2 _ (mb.2 _ hj).1
    exact hit _ _ _ _ a.2 (mx.2 _ a.1).2 (m.2 _ (s _ (mb.2 _ hj).1)).2
  rw [p _ hx,d]
  constructor
  · rintro ⟨y,a,u⟩
    exact ⟨hy,y,a,(subst_iff m (widen mb s) (cal.semantics _ hc _ a)).mpr
      fun j hj => (u _ hj).trans (e j hj)⟩
  · rintro ⟨_,y,a,u⟩
    have t := (subst_iff m (widen mb s) (cal.semantics _ hc _ a)).mp u
    exact ⟨y,a,fun j hj => (t _ hj).trans (e j hj).symm⟩

end IU1796.History

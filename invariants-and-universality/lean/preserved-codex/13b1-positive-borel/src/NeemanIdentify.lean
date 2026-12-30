import NeemanQuotient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T l r U q μ R P G : M.obj}

theorem Carrier.quotient_founded (c : Carrier M Q κ Λ E F T R P G)
    (cl : Classes M F T U q μ) : InternallyWellFounded M U μ := by
  intro A au ne
  obtain ⟨B,b⟩ := M.cut T (push q (M.env A))
    (fun v => ∃ x, M.atPair (v 1) (v 0) x ∧ M.mem x (v 2)) (by sets16410)
  change ∀ t, M.mem t B ↔ M.mem t T ∧ ∃ x, M.atPair q t x ∧ M.mem x A at b
  have mem t (tt : M.mem t T) (xa : M.mem (M.app q t) A) := (b t).mpr ⟨tt,_,(cl.map.2 _ tt).2,xa⟩
  obtain ⟨x,xa⟩ := ne
  obtain ⟨p,pt,rfl⟩ := cl.onto x (au _ xa)
  obtain ⟨v,vb,k⟩ := c.founded B (fun _ h => ((b _).mp h).1) ⟨_,mem p pt xa⟩
  obtain ⟨vt,_,e,h⟩ := (b _).mp vb
  rw [←map_at cl.map e] at h
  refine ⟨_,h,?_⟩
  intro y ya
  obtain ⟨u,ut,rfl⟩ := cl.onto y (au _ ya)
  exact fun d => k _ (mem u ut ya) ((c.reads.2 _ _ ut vt).mpr ((cl.membership _ _ ut vt).mp d))

/-- The collapse selected by recursion on the actual representatives is
the collapse of the genuine equality quotient, with exactly the same range. -/
theorem Carrier.identify (c : Carrier M Q κ Λ E F T R P G) (cl : Classes M F T U q μ) :
    (∃ b, M.Map b U P ∧ M.Onto b U P ∧ M.InjOn b U ∧
      (∀ x y, M.mem x U → M.mem y U → (M.mem (M.app b x) (M.app b y) ↔ M.atPair μ x y)) ∧
      ∀ p, M.mem p T → M.app G p = M.app b (M.app q p)) ∧
    ∀ p v, M.mem p T → M.mem v T →
      (M.app G p = M.app G v ↔ ShortExtenderRead M F p v true) ∧
      (M.mem (M.app G p) (M.app G v) ↔ ShortExtenderRead M F p v false) := by
  obtain ⟨W,b,m,o,i,t,read⟩ := actual_internal_mostowski (c.quotient_founded cl) cl.separates
  obtain ⟨_,z⟩ := M.cartesian T W
  obtain ⟨u,mu,_,a⟩ := internal_compose_graph cl.map m z
  have val p (pt : M.mem p T) : M.app u p = M.app b (M.app q p) :=
    map_at mu ((a _ _).mpr ⟨_,(cl.map.2 _ pt).2,(m.2 _ (cl.map.2 _ pt).1).2⟩)
  have onto : M.Onto u T W := by
    intro y yw
    obtain ⟨x,xu,rfl⟩ := o y yw
    obtain ⟨p,pt,rfl⟩ := cl.onto x xu
    exact ⟨_,pt,val p pt⟩
  have edge p v (pt : M.mem p T) (vt : M.mem v T) :
      M.mem (M.app u p) (M.app u v) ↔ ShortExtenderRead M F p v false := by
    rw [val _ pt,val _ vt,read _ _ (cl.map.2 _ pt).1 (cl.map.2 _ vt).1]
    exact cl.membership _ _ pt vt
  obtain ⟨rfl,rfl⟩ := c.unique mu onto (by
    intro p pt y
    constructor
    · intro yp
      obtain ⟨v,vt,rfl⟩ := onto _ (t _ (mu.2 _ pt).1 _ yp)
      exact ⟨v,vt,(edge _ _ vt pt).mp yp,rfl⟩
    rintro ⟨v,vt,r,rfl⟩
    exact (edge _ _ vt pt).mpr r)
  refine ⟨⟨_,m,o,i,read,val⟩,fun p v pt vt => ⟨?_,edge _ _ pt vt⟩⟩
  rw [val _ pt,val _ vt,←cl.equality _ _ pt vt]
  exact ⟨i _ _ (cl.map.2 _ pt).1 (cl.map.2 _ vt).1,congrArg (M.app b)⟩

end IU13B1.Neeman

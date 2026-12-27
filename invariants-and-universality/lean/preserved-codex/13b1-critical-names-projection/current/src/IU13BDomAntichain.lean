import IU13BDomDecision

/-! A ground family of maximal decision antichains and a single ordinal
bound per row, all chosen before the filter. -/
namespace IU13B1.Dom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large
universe u
variable {M : ZFCModel.{u}} {δ P L D i U : M.obj}

structure Row (M : ZFCModel.{u}) (δ P L D i U : M.obj) : Prop where
  sub : M.sub U P
  anti : Bank13B2.anti M P L U
  dense : ∀ p, M.mem p P → ∃ q, M.mem q U ∧ common M P L q p
  meet : ∀ G, Meets M P L G → ∃ q, G q ∧ M.mem q U
  values : ∀ q, M.mem q U → ∃ y, M.mem y δ ∧ decision M δ P L D i q y

theorem antichains (o : OrderOn M P L) (w : M.mem M.omega δ) (D : M.obj) :
    ∃ H, M.Map H δ (M.power P) ∧ ∀ i, M.mem i δ → Row M δ P L D i (M.app H i) := by
  obtain ⟨T,t⟩ := M.relate δ P (push δ (push P (push L (M.env D))))
    (fun s => ∃ y, M.mem y (s 2) ∧ decision M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1) y)
    (by apply IU16410.ZFCModel.D.some; apply IU16410.ZFCModel.D.both; apply IU16410.ZFCModel.D.atom; apply decision_def)
  change M.Rel _ _ T (fun i p => ∃ y, M.mem y δ ∧ decision M δ P L D i p y) at t
  obtain ⟨H,m,f⟩ := thin_family o δ T
  refine ⟨H,m,?_⟩
  intro i hi
  have u := f _ hi
  have pred (p) (hp : M.mem p P) : ∃ q, M.mem q P ∧ M.atPair T i q ∧ M.atPair L q p := by
    obtain ⟨q,y,hq,e,a,b⟩ := dense_decisions o w D i hp
    exact ⟨q,hq,(t.2 _ _ hi hq).mpr ⟨y,a,b⟩,e⟩
  refine ⟨fun p hp => (u.1 _ hp).1,u.2.1,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,z,l⟩ := pred p hp
    obtain ⟨r,hr,s,hs,e,v⟩ := u.2.2 q ⟨hq,q,hq,z,o.refl _ hq⟩
    exact ⟨r,hr,s,hs,e,o.transitive _ _ _ hs hq hp v l⟩
  · intro G hg
    obtain ⟨S,s⟩ := M.cut P (push T (M.env i))
      (fun v => M.atPair (v 1) (v 2) (v 0)) (by int16410)
    change ∀ p, M.mem p S ↔ M.mem p P ∧ M.atPair T i p at s
    have d : DenseOn M P L S := by
      refine ⟨fun _ e => ((s _).mp e).1,?_⟩
      intro p hp
      obtain ⟨q,hq,z,l⟩ := pred p hp
      exact ⟨q,(s _).mpr ⟨hq,z⟩,l⟩
    obtain ⟨p,x,y⟩ := hg.meets _ d
    exact (agrees o hg u).mp ⟨p,y,((s _).mp x).2⟩
  · intro q hq
    obtain ⟨r,p,hp,z,l⟩ := u.1 _ hq
    obtain ⟨y,hy,e⟩ := (t.2 _ _ hi hp).mp z
    exact ⟨y,hy,decision_stronger o hp r l e⟩

theorem row_bound (h : Inaccessible M δ) (s : Small M δ P) (r : Row M δ P L D i U) :
    ∃ b, M.mem b δ ∧ ∀ q, M.mem q U → ∃ y, M.mem y b ∧ decision M δ P L D i q y := by
  obtain ⟨T,t⟩ := M.relate U δ (push δ (push P (push L (push D (M.env i)))))
    (fun a => decision M (a 2) (a 3) (a 4) (a 5) (a 6) (a 0) (a 1))
    (by apply decision_def)
  change M.Rel _ _ T (decision M δ P L D i) at t
  obtain ⟨f,m,k⟩ := select t r.values
  obtain ⟨b,hb,z⟩ := small_bound h (s.mono (sub_bound r.sub)) m
  exact ⟨b,hb,fun q hq => ⟨_,z _ hq,k _ hq⟩⟩

theorem row_bounds (o : OrderOn M P L) (h : Inaccessible M δ) (s : Small M δ P)
    (D : M.obj) :
    ∃ H B, M.Map H δ (M.power P) ∧ M.Map B δ δ ∧
      ∀ i, M.mem i δ → Row M δ P L D i (M.app H i) ∧
        ∀ q, M.mem q (M.app H i) →
          ∃ y, M.mem y (M.app B i) ∧ decision M δ P L D i q y := by
  obtain ⟨H,m,f⟩ := antichains o h.2.1 D
  obtain ⟨T,t⟩ := M.relate δ δ (push H (push δ (push P (push L (M.env D)))))
    (fun a => ∀ U q, M.atPair (a 2) (a 0) U → M.mem q U →
      ∃ y, M.mem y (a 1) ∧ decision M (a 3) (a 4) (a 5) (a 6) (a 0) q y)
    (by
      apply IU16410.ZFCModel.D.every
      apply IU16410.ZFCModel.D.every
      apply IU16410.ZFCModel.D.imp
      · apply IU16410.ZFCModel.D.atPair
      apply IU16410.ZFCModel.D.imp
      · apply IU16410.ZFCModel.D.atom
      apply IU16410.ZFCModel.D.some
      apply IU16410.ZFCModel.D.both
      · apply IU16410.ZFCModel.D.atom
      apply decision_def)
  change M.Rel _ _ T (fun i b => ∀ U q, M.atPair H i U → M.mem q U →
    ∃ y, M.mem y b ∧ decision M δ P L D i q y) at t
  obtain ⟨B,u,k⟩ := select t (fun i hi => by
    obtain ⟨b,hb,r⟩ := row_bound h s (f i hi)
    refine ⟨b,hb,?_⟩
    intro U q e hq
    rw [← map_at m e] at hq
    exact r q hq)
  exact ⟨H,B,m,u,fun i hi => ⟨f i hi,fun q hq => k i hi _ _ (m.2 _ hi).2 hq⟩⟩

end IU13B1.Dom

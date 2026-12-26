import IU841Ratio
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {h : d.ZF} {b : Money h}

theorem ratioAdd (pb : 0 < b) (x y : Money h) :
    ratio pb (x+y) = ratio pb x + ratio pb y := by
  have z := zf842 h
  apply le_antisymm
  · apply z.compareCuts (ratio pb (x+y)).ok (ratio pb x+ratio pb y).ok
    intro u hu
    obtain ⟨t,nt,e⟩ := (readRatio pb (x+y) u).mp hu
    have pt := qltUpper pb nt
    obtain ⟨p,q,hp,hq,lt⟩ := z.budgetSplit x.ok y.ok (Mass.sum x y) _ e
    have pe (a : Money h) (r : Frac h) (hr : IU842.permits a.val r) :
        IU842.permits (ratio pb a).val (r*recip t pt) :=
      hr.imp (fun n => by change r.n*t.d = 0; rw [n,zero_mul])
        (fun v => (readRatio pb a _).mpr ⟨t,nt,z.lowerQ a.ok v (restore pt r).1⟩)
    exact z.budgetBound (ratio pb x).ok (ratio pb y).ok (Mass.sum _ _) (pe x p hp) (pe y q hq)
      (lt_of_lt_of_le ((qmulSwap pt _ _).mp lt) (qmulSum _ _ _).1)
  · apply z.compareCuts (ratio pb x+ratio pb y).ok (ratio pb (x+y)).ok
    intro u hu
    obtain ⟨p,q,hp,hq,lt⟩ := z.budgetSplit (ratio pb x).ok (ratio pb y).ok (Mass.sum _ _) _ hu
    have pe (a : Money h) (r : Frac h) (hr : IU842.permits (ratio pb a).val r) :
        ∃ s : Frac h, ¬ s.below b.val ∧ ∀ t, t ≤ s → IU842.permits a.val (r*t) := by
      rcases hr with hz|hv
      · obtain ⟨s,ns⟩ := z.bound b.ok
        exact ⟨s,ns,fun t _ => .inl (by change r.n*t.n = 0; rw [hz,zero_mul])⟩
      · obtain ⟨s,ns,rs⟩ := (readRatio pb a r).mp hv
        exact ⟨s,ns,fun _ le => .inr (z.lowerQ a.ok rs (qmulLeft _ le))⟩
    obtain ⟨s,ns,es⟩ := pe x p hp
    obtain ⟨r,nr,er⟩ := pe y q hq
    have go (t : Frac h) (nt : ¬t.below b.val) (ts : t ≤ s) (tr : t ≤ r) :
        u.below (ratio pb (x+y)).val :=
      (readRatio pb _ u).mpr ⟨t,nt,z.budgetBound x.ok y.ok (Mass.sum _ _) (es _ ts) (er _ tr)
        (lt_of_lt_of_le (qmulStrict lt (qltUpper pb nt)) (qmulSum _ _ _).1)⟩
    rcases Q.compareOr s r with sr|rs
    · exact go s ns le_rfl sr.le
    · exact go r nr rs le_rfl

theorem ratioLaw (h : d.ZF) {m : M} (lm : IU842.law d.z d.w (IU842.allY d.Y) m)
    (pb : 0 < IU842.mass (zf842 h) m d.Y) :
    ∃ v, IU842.prob d.z d.w (IU842.allY d.Y) d.Y v ∧
      ∀ a, sub a d.Y → IU842.mass (zf842 h) v a = ratio (h := h) pb (IU842.mass (zf842 h) m a) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  let R (a r : M) := ∃ x, IU842.G m a x ∧ ratioCode d (IU842.mass z m d.Y).val x r
  obtain ⟨v,lv,ev⟩ := z.existsLaw d.Y R (by fm)
    (fun a => ratio (h := h) pb (IU842.mass z m a)) (by
      intro a ay r
      constructor
      · rintro ⟨x,ax,er⟩
        rw [← z.valMass lm ax] at er
        exact (ratioIff (h := h) pb _ r).mp er
      · intro e
        exact ⟨_,z.atMass lm ay,(ratioIff (h := h) pb _ _).mpr e⟩)
    (by rw [z.massZero lm,ratioZero (h := h)]) (by
      intro a t u ay ty uy dj un
      rw [← z.massSplit lm ay ty uy dj un,ratioAdd (h := h)]) (by
      intro f a ff ua gr ay w ub
      apply z.compareCuts (ratio (h := h) pb (IU842.mass z m a)).ok w.ok
      intro p e
      obtain ⟨t,nt,r,ra,op⟩ := (readRatio (h := h) pb _ p).mp e
      obtain ⟨i,c,u,ic,cu,ru⟩ := (lm.2.2.2 _ _ _ ff ua (z.atMass lm ay) gr r).mp ra
      rw [← z.valMass lm cu] at ru
      exact IU842.G.liftSub (ub i c ic) ((readRatio (h := h) pb _ _).mpr ⟨t,nt,r,ru,op⟩))
  have t := z.atMass lv (subRefl d.Y)
  rw [ev d.Y (subRefl d.Y),ratioSelf (h := h)] at t
  exact ⟨v,⟨lv,_,Mass.isOne,t⟩,ev⟩

theorem ratioSmall (h : d.Inputs K) {b : Money h.zf} (pb : 0 < b) :
    ∃ i : NatI h.zf, ∀ a : Money h.zf, (ratio pb a).divN (denomPos h i) ≤ a := by
  obtain ⟨w,pw,wb⟩ := lowerFraction pb
  let i := w.d
  have bd := (gridSmall h i).trans ((NN.feeBelow pw).le.trans wb)
  refine ⟨i,?_⟩
  intro a
  have z := zf842 h.zf
  apply z.compareCuts ((ratio pb a).divN (denomPos h i)).ok a.ok
  intro p t
  obtain ⟨q,nq,eq⟩ := (readRatio pb a _).mp ((Mass.readDiv _ _ p).mp t)
  have gq : Q.grid (denomPos h i) 1 ≤ q :=
    realReflect (bd.trans (le_of_not_gt (mt (Mass.read_lt q b).mpr nq)))
  refine z.lowerQ a.ok eq (le_trans ?_ (qmulLeft _ gq))
  change p.n*(p.d*Dn h i) ≤ (Dn h i*p.n*1)*p.d
  rw [mul_one]
  exact le_of_eq (by ac_rfl)
end
end IU841.Link

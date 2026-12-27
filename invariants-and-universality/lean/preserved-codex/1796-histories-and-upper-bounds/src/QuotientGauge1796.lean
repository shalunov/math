import RoundLimit1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D E : GroupCode M) {d e f : M.obj} {c : Radius M}

def CapCode (M : ZFCModel.{0}) (Q c d z u : M.obj) :=
  ∃ x y, z = M.ordered x y ∧ (¬Ground.Below M u c ∨ ∃ b, M.mem b Q ∧
    Ground.Below M b u ∧ ¬Ground.Below M u b ∧ Test M d x y b)

theorem cap_graph (d : M.obj) (c : Radius M) : ∃ e, ∀ x y, M.mem x E.carrier → M.mem y E.carrier →
    ∀ q : Radius M, q.small e x y ↔ Cap M d x y c q := by
  obtain ⟨Q,h,_⟩ := fractions M
  obtain ⟨P,p⟩ := M.cartesian E.carrier E.carrier
  obtain ⟨R,r⟩ := M.relate P Q (push Q (push (frac c) (M.env d)))
    (fun s => CapCode M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by
      unfold CapCode Test
      repeat first | apply dBelow | apply D.some | apply D.both | apply D.neg |
        apply D.either | apply D.orderedEq | apply D.atom | apply D.atPair)
  change M.Rel P Q R (CapCode M Q (frac c) d) at r
  refine ⟨R,fun x y hx hy q => (r.2 _ _ (prod_hit p hx hy) (h.has q)).trans ?_⟩
  constructor
  · rintro ⟨_,_,eq,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    rcases t with n|⟨u,hu,b,l,v⟩
    · exact .inl (fun a => n (below_iff.mpr a))
    obtain ⟨a,rfl⟩ := (h _).mp hu
    exact .inr ⟨a,⟨below_iff.mp b,fun w => l (below_iff.mpr w)⟩,test_iff.mp v⟩
  · refine fun t => ⟨_,_,rfl,?_⟩
    rcases t with n|⟨a,b,v⟩
    · exact .inl (fun k => n (below_iff.mp k))
    exact .inr ⟨_,h.has a,below_iff.mpr b.1,fun k => b.2 (below_iff.mp k),test_iff.mpr v⟩

def QuotientCuts (d e f : M.obj) (c : Radius M) :=
  ∀ x y, M.mem x D.carrier → M.mem y D.carrier → ∀ q : Radius M,
    q.small e (M.app f x) (M.app f y) ↔ Cap M d x y c q

theorem quotient_core (g : PreGauge D d) (h : Separation D E d f) (low : Strict c (twoRadius M))
    (a : QuotientCuts D d e f c) : GaugeCore E e := by
  have s := h.reps.sub
  have fix := h.reps.fixed
  have read (x y) (hx : M.mem x E.carrier) (hy : M.mem y E.carrier) (q : Radius M) :
      q.small e x y ↔ Cap M d x y c q := by
    have l := a x y (s _ hx) (s _ hy) q
    rw [fix _ hx,fix _ hy] at l
    exact l
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ hx hy => (read _ _ hx hy _).mpr (.inl low.2)
  · exact fun _ _ hx hy q r le b =>
      (read _ _ hx hy r).mpr (((read _ _ hx hy q).mp b).upper le)
  · intro x y hx hy q b
    obtain ⟨r,t,p⟩ := ((read _ _ hx hy q).mp b).round
    exact ⟨r,t.1,t.2,(read _ _ hx hy _).mpr p⟩
  · intro x hx q
    obtain ⟨r,b⟩ := smaller_radius q
    exact (read _ _ hx hx q).mpr (.inr ⟨r,b,g.diag _ (s _ hx) r⟩)
  · intro x y hx hy n
    have k : ¬Near M d x y := fun t =>
      n ((fix _ hx).symm.trans (((h.reps.equal _ _ (s _ hx) (s _ hy)).mpr t).trans (fix _ hy)))
    obtain ⟨p,r,sum,b⟩ := Cap.detect D g (s _ hx) (s _ hy) k c
    exact ⟨p,r,sum,fun t => b ((read _ _ hx hy r).mp t)⟩
  · intro x y hx hy q b
    exact (read _ _ hy hx q).mpr (((read _ _ hx hy q).mp b).imp_right
      (Rounded.symm D g (s _ hx) (s _ hy)))
  · intro x y z hx hy hz q r v sum b t
    exact (read _ _ hx hz v).mpr (Cap.triangle D g (s _ hx) (s _ hy) (s _ hz) sum
      ((read _ _ hx hy q).mp b) ((read _ _ hy hz r).mp t))
  · intro z x y hz hx hy q
    have mu := h.hom.2.2 _ _ (s _ hz) (s _ hx)
    have mv := h.hom.2.2 _ _ (s _ hz) (s _ hy)
    rw [fix _ hz,fix _ hx] at mu
    rw [fix _ hz,fix _ hy] at mv
    rw [read _ _ hx hy,← mu,← mv,a _ _ (product_mem D (s _ hz) (s _ hx))
      (product_mem D (s _ hz) (s _ hy))]
    exact or_congr Iff.rfl (exists_congr (fun r => and_congr Iff.rfl
      (g.left _ _ _ (s _ hz) (s _ hx) (s _ hy) r)))
  · intro z hz q
    obtain ⟨p,k⟩ := Cap.control D g (s _ hz) q c
    refine ⟨p,fun x hx b => ?_⟩
    have l := a _ _ D.unit_mem (s _ hx) p
    have r := a _ _ D.unit_mem (turn_mem D (s _ hz) (s _ hx)) q
    rw [h.hom.2.1,fix _ hx] at l
    rw [h.hom.2.1,h.turn D E (s _ hz) (s _ hx),fix _ hx,fix _ hz] at r
    exact r.mpr (k _ (s _ hx) (l.mp b))

theorem quotient_gauge (g : PreGauge D d) (h : Separation D E d f)
    (low : Strict c (twoRadius M)) : ∃ t e, LeftGauge E t e ∧ QuotientCuts D d e f c := by
  obtain ⟨e,r⟩ := cap_graph E d c
  have a : QuotientCuts D d e f c := fun _ _ hx hy q =>
    (r _ _ (h.reps.map.2 _ hx).1 (h.reps.map.2 _ hy).1 q).trans
      (Cap.change D g hx hy (h.reps.val D hx) (h.reps.val D hy)
        (h.reps.near _ hx) (h.reps.near _ hy)).symm
  obtain ⟨_,q,_⟩ := fractions M
  obtain ⟨t,b⟩ := gauge_of_core E q (quotient_core D E g h low a)
  exact ⟨t,e,b,a⟩

end IU1796.History

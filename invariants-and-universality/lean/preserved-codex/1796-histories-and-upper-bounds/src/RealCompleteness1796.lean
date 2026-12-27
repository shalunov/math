import RealOrderLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f m L : M.obj}

def SupremumProperty (M : ZFCModel.{0}) (S L : M.obj) :=
  ∀ A, M.sub A S → (∃ z, M.mem z A) →
    (∃ b, M.mem b S ∧ ∀ x, M.mem x A → M.atPair L x b) →
      ∃ u, M.mem u S ∧ (∀ x, M.mem x A → M.atPair L x u) ∧
        ∀ b, M.mem b S → (∀ x, M.mem x A → M.atPair L x b) → M.atPair L u b

theorem RealLine.complete (o : RealLine s S f m L) : SupremumProperty M S L := by
  rintro A sub ⟨z,hz⟩ ⟨b,hb,k⟩
  have h := sub _ hz
  obtain ⟨v,rfl⟩ := (o.order.2 _ _ h hb).mp (k _ hz)
  obtain ⟨_,q,w⟩ := o.add.1
  obtain ⟨B,d⟩ := M.cut s.R (push M.empty (push f (push z (M.env A))))
    (fun p => ∃ u x, u = M.ordered (p 1) (p 0) ∧ Mult M (p 2) (p 3) u x ∧ M.mem x (p 4))
    (by unfold Mult; sets16410)
  change ∀ i, M.mem i B ↔ M.mem i s.R ∧ ∃ u x, u = M.ordered M.empty i ∧
    Mult M f z u x ∧ M.mem x A at d
  have code (i : MagnitudeCut s) : M.mem i.obj B ↔ M.mem (joinVal M f z (positiveCode i)) A := by
    rw [d,and_iff_right i.valid]
    have h' := (positive_rep i).mem o.signed
    constructor
    · rintro ⟨_,x,rfl,j,g⟩
      rw [(binary_read q w h h').mp j]
      exact g
    exact fun g => ⟨_,_,rfl,(binary_read q w h h').mpr rfl,g⟩
  have bs : M.sub B s.R := fun _ y => ((d _).mp y).1
  have upper (i : MagnitudeCut s) (hi : M.mem i.obj B) : i ≤ v :=
    (o.shift h i v).mp (k _ ((code i).mp hi))
  obtain ⟨u,p⟩ := cut_sup s.coeff.add.1 ((s.coeff.line _).mp v.valid) (A := B)
    (fun _ y => (s.coeff.line _).mp (bs _ y)) (fun i e => upper ⟨i,bs _ e⟩ e)
  let l : MagnitudeCut s := ⟨u,(s.coeff.line _).mpr p.1⟩
  have g := (positive_rep l).mem o.signed
  have m' := o.add.1.closed h g
  refine ⟨_,m',?_,?_⟩
  · intro x hx
    have ox := sub _ hx
    rcases o.ordered.total _ _ h ox with st|st
    · obtain ⟨i,rfl⟩ := (o.order.2 _ _ h ox).mp st
      exact (o.shift h i l).mpr (p.2.1 _ ((code i).mpr hx))
    exact o.ordered.trans _ _ _ ox h m' st ((o.order.2 _ _ h m').mpr ⟨l,rfl⟩)
  intro y hy cap
  obtain ⟨i,rfl⟩ := (o.order.2 _ _ h hy).mp (cap _ hz)
  apply (o.shift h l i).mpr
  apply p.2.2 _ ((s.coeff.line _).mp i.valid)
  intro j hj
  let a : MagnitudeCut s := ⟨j,bs _ hj⟩
  exact (o.shift h a i).mp (cap _ ((code a).mp hj))

end IU1796.History

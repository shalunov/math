import IU11122AgreementReadback

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Retain all positive rational representatives of the positive part
of a signed cut. Both codes use the model's actual ordered pairs. -/
def PositivePart (V : ZFCModel.{0}) (y w : V.obj) :=
  ∀ q, V.mem q w ↔ PosRat V.toSets q ∧ V.mem (V.ordered V.empty q) y

theorem positive_part (V : ZFCModel.{0}) (y : V.obj) : ∃ w, PositivePart V y w := by
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨w,hw⟩ := V.cut Q (V.env y)
    (fun s => V.mem (V.ordered V.empty (s 0)) (s 1))
    (liftatom (tOrdered (tEmpty V) (tIndex V 0)) (tIndex V 1))
  exact ⟨w,fun q => (hw q).trans (and_congr_left fun _ => hQ _)⟩

theorem positive_above_zero (h : LessQ V (plusQ 0 1) q) :
    ∃ a b : N V, 0 < a ∧ 0 < b ∧ q = plusQ a b := by
  obtain ⟨_,⟨a,b,hb,rfl|⟨_,rfl⟩⟩,lt⟩ := lessQ_iff.mp h
  · exact ⟨a,b,by simpa only [zero_mul,mul_one] using (lt_pp N.one_pos hb).mp lt,hb,rfl⟩
  exact (not_lt_pm _ _ _ _ lt).elim

theorem interior_normalized (cy : SignedCut V y) (part : PositivePart V y w)
    (z : V.mem (plusQ 0 1) y) (top : ∀ q, V.mem q y → LessQ V q (plusQ 1 1))
    (gap : ∃ r, LessQ V r (plusQ 1 1) ∧ ¬ V.mem r y) :
    Normalized V w := by
  obtain ⟨r,lr,nr⟩ := gap
  obtain ⟨a,b,ha,hb,rfl⟩ := positive_above_zero
    (lessQ_iff.mpr ⟨sign_plus _ N.one_pos,(lessQ_iff.mp lr).1,
      signed_cross cy z (lessQ_iff.mp lr).1 nr⟩)
  have miss := mt (fun h => ((part (frac a b)).mp h).2) nr
  have above (i j : N V) (hj : 0 < j) (mij : V.mem (plusQ i j) y) :
      ∃ t, V.mem t w ∧ RatLT V.toSets (frac i j) t := by
    obtain ⟨si,t,mt,lt⟩ := cy.2.2.1 _ mij
    have l := lessQ_iff.mpr ⟨si,(cy.2.2.1 _ mt).1,lt⟩
    have pos : LessQ V (plusQ 0 1) t := by
      rcases (N.nonneg i).eq_or_lt with rfl|hi
      · obtain ⟨k,d,hd,rfl|⟨_,rfl⟩⟩ := (cy.2.2.1 _ mt).1
        · refine lessQ_iff.mpr ⟨sign_plus _ N.one_pos,sign_plus _ hd,(lt_pp N.one_pos hd).mpr ?_⟩
          obtain le := (lt_pp hj hd).mp lt
          rw [zero_mul] at le
          rw [zero_mul,mul_one]
          exact (N.nonneg k).lt_of_ne (fun e => by rw [← e,zero_mul] at le; exact lt_irrefl _ le)
        exact (not_lt_pm _ _ _ _ lt).elim
      exact lessQ_trans (lessQ_iff.mpr ⟨sign_plus _ N.one_pos,si,
        (lt_pp N.one_pos hj).mpr (by rwa [zero_mul,mul_one])⟩) l
    obtain ⟨k,d,hk,hd,rfl⟩ := positive_above_zero pos
    exact ⟨_,(part _).mpr ⟨positive hk hd,mt⟩,(frac_lt hj hd).mpr ((lt_pp hj hd).mp lt)⟩
  obtain ⟨t,mt,_⟩ := above 0 1 N.one_pos z
  obtain ⟨o,wo⟩ := low_set (1 : N V) 1
  have ho := weight_unit N.one_pos wo
  refine ⟨⟨⟨_,positive ha hb,miss⟩,?_,?_⟩,nonempty_set mt,o,ho,?_,?_⟩
  · intro q mq
    obtain ⟨pq,m⟩ := (part q).mp mq
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos pq
    exact ⟨pq,above i j hj m⟩
  · intro p q pp mq lt
    obtain ⟨pq,m⟩ := (part q).mp mq
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos pp
    obtain ⟨k,d,_,hd,rfl⟩ := read_pos pq
    exact (part _).mpr ⟨pp,cy.2.2.2 _ _ (sign_plus _ hj) m ((lt_pp hj hd).mpr
      ((frac_lt hj hd).mp lt))⟩
  · intro q mq
    obtain ⟨pq,m⟩ := (part q).mp mq
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos pq
    exact (ho _).mpr ⟨pq,(frac_lt hj N.one_pos).mpr
      ((lt_pp hj N.one_pos).mp (lessQ_iff.mp (top _ m)).2.2)⟩
  intro eq
  exact miss (eq.symm ▸ (ho _).mpr ⟨positive ha hb,(frac_lt hb N.one_pos).mpr
    ((lt_pp hb N.one_pos).mp (lessQ_iff.mp lr).2.2)⟩)

theorem binary_interior (P : BinaryPushforward V j x b μ d S c F ν)
    (mt : V.mem t x) (notZero : ¬ ZeroCut V (V.app F t))
    (notOne : ¬ Principal V (plusQ 1 1) (V.app F t)) :
    ∃ w, PositivePart V (V.app F t) w ∧ Normalized V w := by
  have cy := (P.eval.signed _).mp (P.eval.graph.2 _ mt).1
  have bounds := P.unit _ mt
  obtain ⟨w,pw⟩ := positive_part V (V.app F t)
  refine ⟨w,pw,interior_normalized cy pw ?_ bounds.2 ?_⟩
  · by_contra no
    apply notZero
    apply principal_zero
    exact fun q => ⟨fun mq => lessQ_iff.mpr ⟨(cy.2.2.1 _ mq).1,sign_plus _ N.one_pos,
      signed_cross cy mq (sign_plus _ N.one_pos) no⟩,bounds.1 q⟩
  by_contra no
  exact notOne fun q => ⟨bounds.2 q,fun l => Classical.byContradiction fun n => no ⟨q,l,n⟩⟩

end
end IU11122

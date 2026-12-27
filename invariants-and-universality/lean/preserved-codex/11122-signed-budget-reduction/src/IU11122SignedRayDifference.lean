import IU11122AgreementCoverReduction

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

theorem ray_exact_weight (law : SignedRayLaw V S c η)
    (br : Bridge V l (frac A B)) (hb : 0 < B) :
    ∃ e, V.mem e c ∧ (∀ y, V.mem y e ↔ V.mem y S ∧ ¬ V.mem l y) ∧
      Weight A B (V.app η e) := by
  obtain ⟨a,d,_,hd,_,rs,e,me,rule,w⟩ := law.2 _ br.valid.1
  have irr := signed_irr br.valid.1
  have eq : A*d = a*B := le_antisymm
    (le_of_not_gt fun h => irr ((bridge_order rs.bridge br).mpr ((frac_lt hd hb).mpr h)))
    (le_of_not_gt fun h => irr ((bridge_order br rs.bridge).mpr ((frac_lt hb hd).mpr h)))
  refine ⟨e,me,rule,(weight_scale hb hd).mp ?_⟩
  rw [eq,mul_comm B d]
  exact (weight_scale hd hb).mpr w

/-- Subtract the exact masses of two nested closed rays in the same signed line. -/
theorem signed_half_open_weight (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η)
    (bl : Bridge V l (frac A B)) (br : Bridge V r (frac C D))
    (hb : 0 < B) (hd : 0 < D) (eq : A*D + K = C*B) :
    ∃ e, V.mem e c ∧
      (∀ y, V.mem y e ↔ V.mem y S ∧ V.mem l y ∧ ¬ V.mem r y) ∧
      Weight K (B*D) (V.app η e) := by
  obtain ⟨u,mu,hu,wu⟩ := ray_exact_weight law bl hb
  obtain ⟨v,mv,hv,wv⟩ := ray_exact_weight law br hd
  have sub : V.sub u v := by
    intro t mt
    obtain ⟨st,n⟩ := (hu t).mp mt
    refine (hv t).mpr ⟨st,fun m => ?_⟩
    have h := (frac_lt hd hb).mp ((bridge_order br bl).mp
      (signed_cross ((hs t).mp st) m bl.valid.1 n))
    exact h.not_ge (eq ▸ le_add_of_nonneg_right (a := A*D) (N.nonneg K))
  obtain ⟨e,dif⟩ := difference V.laws v u
  have me := law.1.1.2.2.1 _ _ _ mv mu dif
  refine ⟨e,me,?_,?_⟩
  · intro y
    rw [dif y,hv y,hu y]
    tauto
  have dis : Disjoint V.toSets u e := fun y m l => ((dif y).mp l).2 m
  have cover : UnionOf V.toSets u e v := by
    intro y
    rw [dif y]
    exact ⟨fun m => or_iff_not_imp_left.mpr (fun n => ⟨m,n⟩),
      fun l => l.elim (sub y) And.left⟩
  have ad := law.1.2.2.2.2.2.1 _ _ _ mu me dis cover
  obtain ⟨z,wz⟩ := low_set K (B*D)
  have hd' := times_pos hb hd
  have wr : Weight (A*D+K) (B*D) (V.app η v) := by
    rw [eq,mul_comm B D]
    exact (weight_scale hd hb).mpr wv
  have add := weight_add hd' ((weight_scale hb hd).mpr wu) wz wr
  rw [cut_add_cancel_left (weight_cut hb wu) (law.1.2.2.1 _ me)
    (weight_cut hd' wz) (weight_cut hd wv) ad add]
  exact wz

end
end IU11122

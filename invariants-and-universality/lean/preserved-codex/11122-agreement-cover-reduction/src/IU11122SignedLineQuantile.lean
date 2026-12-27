import IU11122BinaryInterior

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

/-- Route exactly the all-zero and all-one paths to signed zero. -/
theorem exceptional_paths (P : BinaryPushforward V j x b μ d S c F ν) :
    ∃ H, V.mem H b ∧ V.app μ H = V.empty ∧ ∀ t, V.mem t x →
      (V.mem t H ↔ ZeroCut V (V.app F t) ∨ Principal V (plusQ 1 1) (V.app F t)) := by
  obtain ⟨u,v,_,hu,hv,_,_,endpts⟩ := P.extremes
  have pr := P.product.2.2.2.1
  have left : Observed V x b (fun t => t = u) :=
    ⟨_,hu.2.1,fun t _ => Forcing.singleton_iff V.laws u t⟩
  have right : Observed V x b (fun t => t = v) :=
    ⟨_,hv.2.1,fun t _ => Forcing.singleton_iff V.laws v t⟩
  obtain ⟨H,mH,Ht⟩ := realize_observed pr.1 (obs_or pr.1 left right)
  refine ⟨H,mH,null_patch_step pr hu.2.1 hv.2.1 mH ?_ hu.2.2.1 hv.2.2.1,?_⟩
  · intro t
    rw [Ht t,Forcing.singleton_iff V.laws,Forcing.singleton_iff V.laws]
    exact and_iff_right_of_imp (by rintro (rfl|rfl); exact hu.1; exact hv.1)
  intro t mt
  rw [Ht t,(endpts t mt).1,(endpts t mt).2]
  exact and_iff_right mt

def QuantileAt (V : ZFCModel.{0}) (F H z t y : V.obj) :=
  (V.mem t H → y = z) ∧ (¬ V.mem t H → ∃ a, V.atPair F t a ∧
    ∀ s q, Bridge V s q → (V.mem s y ↔ V.mem (V.ordered V.empty q) a))

theorem dQuantileAt (V : ZFCModel.{0}) (F H z t y : Nat) :
    V.D (fun e => QuantileAt V (e F) (e H) (e z) (e t) (e y)) := by
  unfold QuantileAt
  repeat' first | apply dBridge | apply D.both | apply D.some | apply D.neg | apply D.imp |
    apply D.atom | apply D.equal | apply D.atPair | apply D.every | apply D.iff
  exact liftatom (tOrdered (tEmpty V) (tIndex V 0)) (tIndex V 2)

theorem quantile_graph (P : BinaryPushforward V j x b μ d S c F ν)
    (mz : V.mem z S) (ends : ∀ t, V.mem t x →
      (V.mem t H ↔ ZeroCut V (V.app F t) ∨ Principal V (plusQ 1 1) (V.app F t))) :
    ∃ g, V.Map g x S ∧ ∀ t, V.mem t x → (V.mem t H → V.app g t = z) ∧
      (¬ V.mem t H → ∀ s q, Bridge V s q →
        (V.mem s (V.app g t) ↔ V.mem (V.ordered V.empty q) (V.app F t))) := by
  obtain ⟨r,rel⟩ := V.relate x S (push F (push H (V.env z)))
    (fun e => QuantileAt V (e 2) (e 3) (e 4) (e 0) (e 1))
    (dQuantileAt V 5 6 7 0 1)
  change V.Rel x S r (QuantileAt V F H z) at rel
  obtain ⟨g,mg,read⟩ := select rel (by
    intro t mt
    by_cases edge : V.mem t H
    · exact ⟨_,mz,fun _ => rfl,fun n => (n edge).elim⟩
    obtain ⟨nz,no⟩ := not_or.mp (fun h => edge ((ends _ mt).mpr h))
    obtain ⟨w,pw,norm⟩ := binary_interior P mt nz no
    obtain ⟨y,ps⟩ := make_psi V w
    refine ⟨y,(P.eval.signed _).mpr (psi_signed norm ps),fun h => (edge h).elim,
      fun _ => ⟨_,(P.eval.graph.2 _ mt).2,?_⟩⟩
    intro s q bs
    exact (psi_test norm ps bs).trans ((pw q).trans (and_iff_right bs.valid.2.1)))
  refine ⟨g,mg,fun t mt => ⟨(read _ mt).1,?_⟩⟩
  intro out s q bs
  obtain ⟨a,edge,law⟩ := (read t mt).2 out
  rw [map_at P.eval.graph edge]
  exact law s q bs

structure SignedQuantile (V : ZFCModel.{0}) (x b μ S c F H z g η : V.obj) : Prop where
  zero : V.mem z S ∧ ZeroCut V z
  event : V.mem H b
  null : V.app μ H = V.empty
  ends : ∀ t, V.mem t x →
    (V.mem t H ↔ ZeroCut V (V.app F t) ∨ Principal V (plusQ 1 1) (V.app F t))
  defaultZero : ∀ t, V.mem t x → V.mem t H → V.app g t = z
  inverse : ∀ t, V.mem t x → ¬ V.mem t H → ∀ s q, Bridge V s q →
    (V.mem s (V.app g t) ↔ V.mem (V.ordered V.empty q) (V.app F t))
  measurable : Meas V.toSets x b S c g
  prob : Probability V.toSets S c η
  push : PushLaw V x b μ c g η

theorem signed_quantile (P : BinaryPushforward V j x b μ d S c F ν) :
    ∃ H z g η, SignedQuantile V x b μ S c F H z g η := by
  obtain ⟨H,mH,null,ends⟩ := exceptional_paths P
  obtain ⟨z,mz,zero⟩ := projection_zero P.eval.signed
  obtain ⟨g,mg,read⟩ := quantile_graph P mz ends
  have pr := P.product.2.2.2.1
  have meas : Meas V.toSets x b S c g := by
    apply ray_meas pr.1 P.rays mg
    intro s
    by_cases sq : SignedQ V s
    · obtain ⟨q,hq⟩ := sq.rise
      have obs := pull_observed P.measurable (obs_ray P.rays (V.ordered V.empty q))
      have exc : Observed V x b (fun t => V.mem t H) := ⟨_,mH,fun _ _ => Iff.rfl⟩
      refine obs_congr (obs_or pr.1 (obs_and pr.1 exc (obs_const pr.1 (V.mem s z)))
        (obs_and pr.1 (obs_not pr.1 exc) obs)) ?_
      intro t mt
      by_cases hit : V.mem t H
      · rw [(read t mt).1 hit]
        exact ⟨fun h => (h.resolve_right (fun k => k.1 hit)).2,fun m => .inl ⟨hit,m⟩⟩
      rw [(read t mt).2 hit s q hq.bridge]
      exact ⟨fun h => (h.resolve_left (fun k => hit k.1)).2,fun m => .inr ⟨hit,m⟩⟩
    refine obs_congr (obs_const pr.1 False) ?_
    exact fun t mt => iff_of_false id fun m =>
      sq ((((P.eval.signed _).mp (mg.2 t mt).1).2.2.1 _ m).1)
  obtain ⟨η,prob,law⟩ := push_probability pr P.rays.1 meas
  exact ⟨H,z,g,η,⟨mz,zero⟩,mH,null,ends,fun t mt => (read t mt).1,
    fun t mt => (read t mt).2,meas,prob,law⟩

end
end IU11122

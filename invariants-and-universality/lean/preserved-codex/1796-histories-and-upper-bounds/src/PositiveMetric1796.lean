import SmallGroupHost1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- One internal host is chosen before every eligible guest of the class. -/
def UniversalMetric (M : ZFCModel.{0}) (cl : GroupCode M → Prop) :=
  ∃ E : GroupCode M, ∃ t d, M.AtMost E.carrier M.K ∧ LeftGauge E t d ∧ Metrizable E t ∧
    WeightLE E t M.K ∧ cl E ∧
    ∀ (G : GroupCode M) s, Metrizable G s → WeightLE G s M.K → cl G →
      ∃ f, TopEmbedding G E s t f

theorem compress_stage (gch : M.GCH) {κ Z : M.obj} {cl : GroupCode M → Prop}
    (stage : Stage M M.K κ Z cl)
    (stable : ∀ G E : GroupCode M, cl G → (Abelian G → Abelian E) →
      (∀ W, Satisfies G W → Satisfies E W) → cl E) : UniversalMetric M cl := by
  obtain ⟨G,t,d,p,a,_,_,recv⟩ := stage
  obtain ⟨E,v,e,b,g,h,w,l,j,m⟩ := compress G gch p.gauge
  exact ⟨E,v,e,b,g,h,w,stable G E a l j,fun J s k u c =>
    m J s k.toGroupTopology (ground_size J gch k u) (recv J s k u c)⟩

/-- The three positive metrizable-group assertions of the printed
    theorem at the indicated aleph, in one and the same GCH model. -/
theorem positive_metric_groups (M : ZFCModel.{0}) (gch : M.GCH) :
    M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
    UniversalMetric M (fun _ => True) ∧ UniversalMetric M Abelian ∧
    ∀ W, WordSystem M W → UniversalMetric M (fun G => Satisfies G W) := by
  obtain ⟨spec,_,_,_,_,_,_,_,_,_,_,_,all,ab,law⟩ := positive_product_stage M gch
  refine ⟨M.laws.omegaOne_spec,spec,compress_stage gch all (fun _ _ h _ _ => h),
    compress_stage gch ab (fun _ _ h p _ => p h),?_⟩
  intro W well
  obtain ⟨_,_,a⟩ := law _ well
  exact compress_stage gch a (fun _ _ h _ p => p W h)

end IU1796.History

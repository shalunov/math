module
public import ECCountDepthPhysicalCode16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Uniform Phase15 Divisor16 EACJensen16 EACJensen16.Raw16
variable {k:ℕ}{F G:Plane→ℂ}{R:CR ((k+1)+1)→CR 3→Prop}
def GermRead (q:Vec k)(t:ℂ)(x:Plane):Prop:=
  ∀ᶠv in 𝓝 x,∀s:ℂ,R (encode (Fin.cons s (Fin.cons t q))) (clockCoder (t,v)) ↔ F v=0 ∧ G v=s
theorem read_frontier {q:Vec k}{t:ℂ}{a:ℝ}(ap:0≤a){x:Plane}(raw:GermRead (R:=R) (F:=F) (G:=G) q t x):
    frontierCode R (pack q t (a^2)) (planeHome x) ↔ x∈depthBoundary F G a ∧¬F=ᶠ[𝓝 x] 0:=by
  have scan(K:TestKind):∀ᶠv in 𝓝 x,sampled K R (pack q t (a^2)) (planeHome v) ↔ F v=0 ∧sample K (a^2) (G v):=by
    filter_upwards [raw] with v hv
    have gg (s:ℂ):physGraph R (pack q t (a^2)) (planeHome v) s ↔ F v=0 ∧G v=s:=by
      have hs:R (encode (Fin.cons s (Fin.cons t q))) (encode (vecClock (t,v))) ↔ F v=0 ∧G v=s:=hv s
      simpa only [physGraph,slotParam,pack,Fin.tail_cons,decoded,Fin.cons_zero,Homeomorph.symm_apply_apply] using hs
    change (∃s:Vec 1,physGraph R _ _ (s 0) ∧ sample K (a^2) (s 0)) ↔ _
    constructor
    · rintro ⟨s,e,sam⟩;obtain ⟨van,eq⟩:=(gg _).mp e;exact ⟨van,eq.symm ▸ sam⟩
    · rintro ⟨fz,sam⟩;exact ⟨fun _=>G v,(gg _).mpr ⟨fz,rfl⟩,sam⟩
  have level(v):sample .level (a^2) (G v) ↔ ‖G v‖=a:=by
    change Complex.normSq _=_ ↔ _;rw [Complex.normSq_eq_norm_sq]
    exact sq_eq_sq₀ (norm_nonneg _) ap
  have above(v):sample .above (a^2) (G v) ↔ a<‖G v‖:=by
    change _<Complex.normSq _ ↔ _;rw [Complex.normSq_eq_norm_sq]
    exact sq_lt_sq₀ ap (norm_nonneg _)
  have eq0:=((scan .level).self_of_nhds).trans (and_congr_right fun _=>level x)
  have up: (∃ᶠv in 𝓝 x,sampled .above R (pack q t (a^2)) (planeHome v)) ↔ ∃ᶠv in 𝓝 x,F v=0 ∧a<‖G v‖:=
    frequently_congr ((scan .above).mono fun v e=>e.trans (and_congr_right fun _=>above v))
  have out:(∃ᶠv in 𝓝 x,¬sampled .root R (pack q t (a^2)) (planeHome v)) ↔ ¬F=ᶠ[𝓝 x] 0:=by
    have eq:(∃ᶠv in 𝓝 x,F v≠0) ↔ ¬F=ᶠ[𝓝 x] 0:=by simp only [Filter.Frequently,not_not,EventuallyEq,Pi.zero_apply]
    apply Iff.trans _ eq
    apply frequently_congr
    filter_upwards [scan .root] with v e
    exact not_congr (e.trans (by simp [sample]))
  change (_ ∧CloseAt _ _ ∧ CloseAt _ _) ↔ _
  rw [eq0,close_iff,close_iff,mem_closure_iff_frequently,mem_closure_iff_frequently,←planeHome.map_nhds_eq x]
  change ((F x=0 ∧‖G x‖=a) ∧ (∃ᶠv in 𝓝 x,sampled .above R _ (planeHome v)) ∧(∃ᶠv in 𝓝 x,¬sampled .root R _ (planeHome v))) ↔ _
  rw [up,out];change _ ↔ (F x=0 ∧‖G x‖=a ∧_) ∧_;tauto
end EAC.ResultI.Weighted15.BoundaryNet
end

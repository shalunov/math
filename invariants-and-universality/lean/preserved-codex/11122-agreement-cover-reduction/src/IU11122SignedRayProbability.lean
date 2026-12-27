import IU11122SignedLineQuantile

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

theorem measure_le_off_patch (pr : Probability V.toSets x b μ)
    (ma : V.mem A b) (mb : V.mem B b) (mh : V.mem H b) (zero : V.app μ H = V.empty)
    (sub : ∀ t, V.mem t x → ¬ V.mem t H → V.mem t A → V.mem t B) :
    V.sub (V.app μ A) (V.app μ B) := by
  obtain ⟨u,du⟩ := difference V.laws A B
  have mu := pr.1.2.2.1 _ _ _ ma mb du
  have nul : V.app μ u = V.empty := by
    have l : V.sub u H := by
      intro t mt
      obtain ⟨ta,tb⟩ := (du t).mp mt
      have tx := (V.laws.power_spec _ _).mp (pr.1.1 _ ma) _ ta
      exact Classical.byContradiction fun no => tb (sub _ tx no ta)
    have le := measure_mono pr mu mh l
    rw [zero] at le
    exact empty_bound le
  obtain ⟨v,dv⟩ := difference V.laws A u
  have mv := pr.1.2.2.1 _ _ _ ma mu dv
  have bound := measure_mono pr mv mb (by
    intro t mt
    obtain ⟨ta,tu⟩ := (dv t).mp mt
    exact Classical.byContradiction fun no => tu ((du t).mpr ⟨ta,no⟩))
  have add := pr.2.2.2.2.2.1 v u A mv mu
    (fun t tv tu => ((dv t).mp tv).2 tu) (by
      intro t
      rw [dv t]
      exact ⟨fun m => or_iff_not_imp_right.mpr fun no => ⟨m,no⟩,
        fun h => h.elim And.left (fun l => ((du t).mp l).1)⟩)
  have eq : V.app μ v = V.app μ A := by
    rcases add with ⟨h,k⟩|⟨_,k⟩|⟨_,n,_⟩
    · exact h.trans (nul.symm.trans k)
    · exact k
    exact (n nul).elim
  rwa [← eq]

theorem signed_cdf_at (P : BinaryPushforward V j x b μ d S c F ν)
    (L : SignedQuantile V x b μ S c F H z g η)
    (a D : N V) (hd : 0 < D) (br : Bridge V s (frac a D)) :
    ∃ A, V.mem A c ∧ (∀ y, V.mem y A ↔ V.mem y S ∧ ¬ V.mem s y) ∧
      Weight a D (V.app η A) := by
  obtain ⟨A,ma,rule⟩ := realize_observed P.rays.1 (obs_not P.rays.1 (obs_ray P.rays s))
  obtain ⟨u,mu,pu⟩ := L.measurable.2 _ ma
  obtain ⟨B,v,_,cl,mv,pv,eq,w⟩ := rational_closed_lower P a D hd
    ((inside_frac hd).mp br.valid.2).2.le
  have same (t) (mt : V.mem t x) (no : ¬ V.mem t H) : V.mem t u ↔ V.mem t v := by
    rw [pu t,pv t,rule _,closed_lower_iff.mp cl _,L.inverse _ mt no _ _ br,
      and_iff_right (L.measurable.1.2 _ mt).1,and_iff_right (P.eval.graph.2 _ mt).1]
    rfl
  have pr := P.product.2.2.2.1
  have mass : V.app μ u = V.app μ v := V.laws.ext _ _ fun q =>
    ⟨measure_le_off_patch pr mu mv L.event L.null (fun t m n => (same t m n).mp) q,
     measure_le_off_patch pr mv mu L.event L.null (fun t m n => (same t m n).mpr) q⟩
  refine ⟨A,ma,rule,?_⟩
  rwa [L.push _ _ ma mu pu,mass,← eq]

/-- The closed lower ray at s has probability φ(s), for every
signed representative, using the actual positive ratio of its Rise. -/
def SignedRayLaw (V : ZFCModel.{0}) (S c η : V.obj) :=
  Probability V.toSets S c η ∧ ∀ s, SignedQ V s →
    ∃ a D : N V, 0 < a ∧ 0 < D ∧ a < D ∧ Rise V s (frac a D) ∧
      ∃ A, V.mem A c ∧ (∀ y, V.mem y A ↔ V.mem y S ∧ ¬ V.mem s y) ∧
        Weight a D (V.app η A)

theorem signed_ray_probability (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c) :
    ∃ η, SignedRayLaw V S c η := by
  obtain ⟨j,x,b,μ,fair⟩ := IU11121.ProductSpace.fair_product V V.one
  obtain ⟨d,hd⟩ := make_dyadic V
  obtain ⟨F,ν,P⟩ := binary_on_product fair hd hs rc
  obtain ⟨H,z,g,η,L⟩ := signed_quantile P
  refine ⟨η,L.prob,?_⟩
  intro s sq
  obtain ⟨q,h⟩ := sq.rise
  obtain ⟨a,D,ha,hD,rfl⟩ := read_pos h.valid.2.1
  exact ⟨a,D,ha,hD,((inside_frac hD).mp h.valid.2).2,h,signed_cdf_at P L a D hD h.bridge⟩

end
end IU11122

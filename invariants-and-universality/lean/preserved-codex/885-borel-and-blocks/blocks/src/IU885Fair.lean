import IU885Cardinal
import IU885Continuous

/-! Fairness on the original Borel domain. The binary characteristic
chart, event transport, cuts and graph all live in the one structure. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ n d r A v : M}

theorem cylinder_borel (m : n ∈ₘ ωₘ) (j : r ∈ₘ power ωₘ) (b : IU845.Cylinder (power ωₘ) n r A) :
    IU845.Borel ωₘ (power ωₘ) A :=
  ⟨fun _ e => ((b _).mp e).1,fun _ _ t => t _ _ _ m j b⟩

theorem Law.cylinder (h : Law c f μ) (m : n ∈ₘ ωₘ) (k : twoPower n d)
    (j : r ∈ₘ power ωₘ) (b : IU845.Cylinder (power ωₘ) n r A) (e : edge μ A v) :
    IU845.FractionValue ωₘ (1 : Num (zf822 M)).val d v := by
  obtain ⟨X,a,_,t⟩ := h.image e
  obtain ⟨s,p⟩ := h.bij.1.2.1 _ j
  have u := mass_cylinder (zf822 M) ((h.carrier _).mp (h.bij.1.val p).2) (nat822.mpr m)
    (h.cylinder_image p m b a) k
  let q := ratOf (zf822 M) (u.typed (zf822 M)).1
  exact value_agree (t.rat (h.in_carrier a) q
    ((finite_content (zf822 M)).wt_below (show wt X q from u)))

theorem Law.fair (h : Law c f μ) (ad : AD M) :
    IU845.Fair ωₘ (power ωₘ) (IU851.Join.full (model M)) μ := by
  refine ⟨⟨⟨h.graph,fun _ _ => h.zero_value,fun _ _ _ _ _ _ => h.additive ad,h.continuous ad⟩,
    h.full⟩,fun n m => ?_⟩
  obtain ⟨d,k⟩ := twoPower_exists (zf822 M) (nat822.mpr m)
  obtain ⟨A,b⟩ := (IU851.Join.host (model M)).cylinder (power ωₘ) n ∅ₘ
  have j : (∅ₘ : M) ∈ₘ power ωₘ := power_spec.mpr (empty_sub _)
  obtain ⟨v,e,_⟩ := h.graph.2 _ (cylinder_borel m j b)
  have a := h.cylinder m k j b e
  refine ⟨power n,d,(1 : Num (zf822 M)).val,(0 : Num (zf822 M)).val,v,(model M).power_spec n,
    nat822.mp k.2.1,power_count k,Num.is_zero (zf822 M),(0 : Num (zf822 M)).is_next,a,?_⟩
  intro r B hr u
  obtain ⟨w,t,_⟩ := h.graph.2 _ (cylinder_borel m hr u)
  have a' := h.cylinder m k hr u t
  have eq : w = v := ZF.ext fun p => (a' p).trans (a p).symm
  exact eq ▸ t

theorem fair_graph (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ μ : M, IU845.Fair ωₘ (power ωₘ) (IU851.Join.full (model M)) μ ∧ ∃ c f, Law c f μ := by
  obtain ⟨c,f,g⟩ := chart_exists M
  obtain ⟨μ,h⟩ := law_exists g
  exact ⟨μ,h.fair ad,c,f,h⟩
end InvariantsUniversality.Internal884.Q885.Transfer

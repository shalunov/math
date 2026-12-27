import IU11122HorizontalCharges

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
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {L δ β D₀ B₀ : V.obj}

theorem horizontal_zero (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (book : OpenBook V S c J H) (len : LengthGraph V J h) (rq : RecipeQueries V J I T q)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (safe : SafeParameter V L q J h g v)
    (tab : SectionTable V S δ q H g X W)
    (jl : JointFullLocus V S c y δ ν a W B₀ Y β D₀ e s R)
    (mv : V.mem v y) : V.app η (V.app R v) = V.empty := by
  have mr := (jl.realSections.2 _ mv).1
  by_contra ne
  obtain ⟨m,hm,hit⟩ := (nonempty_reciprocal_iff (law.1.2.2.1 _ mr)).mp ne
  obtain ⟨_,_,_,u,run,_,_,small,read⟩ := safe_section hs rc law book len rq fin safe hm
  have sub : V.sub (V.app R v) u := by
    intro z mz
    obtain ⟨sz,pair⟩ := (jl.reals v mv z).mp mz
    have entry := ((jl.intersection _).mp pair).2 _ m.num
    have sec := (jl.vertical _ m.num z v sz mv).mp entry
    exact (read _).mpr ((tab.2.2 _ m.num z sz _).mp sec)
  exact small (measure_mono law.1 mr run.measured sub _ hit)

theorem factor_joint_null (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (book : OpenBook V S c J H) (len : LengthGraph V J h) (rq : RecipeQueries V J I T q)
    (alg : Algebra V j x b) (mf : V.Map f V.omega b)
    (fac : SectionFactor V j x b μ S q H f X U t s y δ r ν g W a)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (all : ∀ v, V.mem v t → SafeParameter V L q J h f v)
    (loc : ∀ z, V.mem z B₀ ↔ V.mem z S ∧
      ∀ n, V.mem n V.omega → Stronger V.toSets ν a (V.app W (V.ordered n z))) :
    ∃ Y β D₀ e l R, JointFullLocus V S c y δ ν a W B₀ Y β D₀ e l R ∧
      ∀ v, V.mem v a → V.app η (V.app R v) = V.empty := by
  obtain ⟨Y,α,D,u,l,R,jl⟩ := joint_full_locus hs rc book rq fac.prob fac.tags fac.sections
    fac.positive loc
  exact ⟨Y,α,D,u,l,R,jl,fun v mv => horizontal_zero hs rc law book len rq fin
    (safe_section_factor alg mf fac fin all mv) fac.sections jl
    ((V.laws.power_spec _ _).mp (fac.prob.1.1 _ fac.positive.1) _ mv)⟩

end
end IU11122

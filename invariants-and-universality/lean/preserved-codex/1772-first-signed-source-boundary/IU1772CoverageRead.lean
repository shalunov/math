import IU1772CoverageObstacles
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Use the actual height formula, rather than an arbitrary ground
matrix. Each assertion refers to the projection of this one generic. -/

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (B : GroundZF M) (N : Code P)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "V₀" => heights P B ht N
local notation "s₀" => stageInput W P Q₀ hn ht hk (And.left (heights_read P B ht N))

theorem source_alternative (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (reg : Regular M n) (nt : Next M n t)
    {G : Set (s₀).next.Conditions} (hG : Generic (s₀).next G)
    {Z : Code (s₀).next} (hz : ReadsTable (s₀).next (s₀).TagEvents Z)
    (hx : x ∈ t) (missing : x ∉ imageDomain t (Z.get G)) :
    let Ga := (s₀).prefixFilter G
    let Gp := front W P Q₀ Ga
    (K ≠ ∅ ∧ SignFailure W P hn ht hy V₀ Ga x K) ∨
    ((∃ p ∈ Gp, ∃ a ∈ M, a ⊆ t ∧ SmallIn M n a ∧ BoundedBelow P n t V₀ x a p) ∧
      NarrowTraces M (extension P Gp) n t (N.get Gp) x ∧
      ¬ RisingTraces M (extension P Gp) n t (N.get Gp) x) := by
  intro Ga Gp
  have wg := front_generic W P Q₀ ((s₀).generic hG)
  rcases failure_witness W P hn ht hy hk (heights_read P B ht N).1 hd dn hi reg hx hG hz missing with bad|k
  · have fail := settlement_failure W P hn ht hy hd dn hi reg bad
    exact .inl ⟨nonempty_guest W P hn ht hy hx fail,fail⟩
  have short : NarrowTraces M (extension P Gp) n t (N.get Gp) x := by
    obtain ⟨p,hp,a,ha,sub,sm,h⟩ := k
    exact ⟨a,ha,sub,sm,bound_traces P ht B N wg hp h⟩
  exact .inr ⟨k,short,exclude_rising W hn reg.1 nt.2.1.1 short⟩

theorem all_outside {N : ZFSet.{u}} (nt : Next M n t) (partition : TargetPartition t A)
    (read : ∀ x z, pair x z ∈ part t t A →
      x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧ TraceAt N t ∅ j z) :
    imageDomain t A = ∅ ∧ imageDomain t A ≠ t ∧ part t t A = ∅ ∧
      ∀ z ∈ t, outside t z ∈ A := by
  have no (x z) (e : pair x z ∈ part t t A) : False := by
    obtain ⟨_,_,_,_,_,_,k,_⟩ := read x z e
    exact notMem_empty _ k
  have dom : imageDomain t A = ∅ := by
    apply (eq_empty _).mpr
    intro x hx
    obtain ⟨xt,z,hz,e⟩ := domain_iff.mp hx
    exact no x z (part_pair.mpr ⟨e,xt,hz⟩)
  refine ⟨dom,fun e => notMem_empty n ((e.symm.trans dom) ▸ nt.1),?_,?_⟩
  · apply (eq_empty _).mpr
    intro w hw
    obtain ⟨x,_,z,_,rfl⟩ := mem_prod.mp (mem_inter.mp hw).2
    exact no x z hw
  · intro z hz
    apply (partition.2 z hz).2.1.mpr
    rintro ⟨x,xt,e⟩
    exact no x z (part_pair.mpr ⟨e,xt,hz⟩)

end MixedBV.Ground.Relative.Native.Signed
end

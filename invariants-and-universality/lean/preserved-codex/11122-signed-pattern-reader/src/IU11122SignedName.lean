import IU11122SignedTransport

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

open IU16410.CohenRealization.BinaryNames (childBound)
variable {τ σ β Q T : V.obj}

/-- Inside the separation name, q is slot 0, τ slot 1 and the
checked graph slot 2. Bind s and ask for s ∈ τ and (s,q) ∈ graph. -/
def liftFormula : Formula :=
  Syntax.ex (Syntax.both (.mem 0 2) (Syntax.entry 3 0 1))

theorem lift_holds (V : ZFCModel.{0}) (env : Nat → V.obj) (q : V.obj) :
    liftFormula.holds V.mem (push q env) ↔
      ∃ s, V.mem s (env 0) ∧ V.atPair (env 1) s q := by
  unfold liftFormula
  rw [Syntax.holds_ex V.toSets]
  apply exists_congr
  intro s
  rw [Syntax.holds_both V.toSets,Syntax.holds_entry V.toSets _ V.laws]
  rfl

/-- This is the actual ground membership specification supplied by
subset_code. No generic occurs in its definition. -/
def FixedSub (R : Forcing.Order V.toSets) (a σ : V.obj) (φ : Formula)
    (env : Nat → V.obj) :=
  ∀ u p, V.atPair σ u p ↔ Entry R p u a ∧ Forces R (push u env) φ p

theorem fixed_sub_value {φ : Formula} {env : Nat → V.obj}
    (code : FixedSub R a σ φ env) (z : gen.Domain) :
    gen.mem z (gen.name σ) ↔
    gen.mem z (gen.name a) ∧ φ.holds gen.mem (push z (gen.name ∘ env)) := by
  rw [gen.members z σ]
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨⟨q,pq,entry⟩,truth⟩ := (code u p).mp m
    rw [← on_push]
    exact ⟨(gen.members _ _).mpr ⟨u,q,gen.weaker _ hp _ pq,entry,rfl⟩,
      (gen.truth _ _).mpr ⟨p,hp,truth⟩⟩
  rintro ⟨m,h⟩
  obtain ⟨u,q,hq,e,rfl⟩ := (gen.members z a).mp m
  rw [← on_push] at h
  obtain ⟨p,hp,force⟩ := (gen.truth _ _).mp h
  obtain ⟨r,hr,rp,rq⟩ := gen.directed _ hp _ hq
  exact ⟨u,r,hr,(code u r).mpr ⟨⟨q,rq,e⟩,monotone R _ _ force rp⟩,rfl⟩

def NormalName (τ σ : V.obj) :=
  ∃ Q B a β T, (∀ q, V.mem q Q ↔ PosRat V.toSets q) ∧ Thresholds V B ∧
    Checked V P.carrier Q a ∧ Checked V P.carrier B β ∧
    V.Product (childBound V a) P.carrier T ∧ V.mem σ (V.power T) ∧
    FixedSub R a σ liftFormula (push τ (V.env β))

theorem make_normal_name (τ : V.obj) : ∃ σ, NormalName P τ σ := by
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨B,hB⟩ := make_thresholds V
  obtain ⟨a,ha⟩ := labels_total V P.carrier Q
  obtain ⟨β,hβ⟩ := labels_total V P.carrier B
  obtain ⟨T,hT⟩ := V.cartesian (childBound V a) P.carrier
  obtain ⟨σ,m,c⟩ := subset_code P a T hT liftFormula (push τ (V.env β))
  exact ⟨σ,Q,B,a,β,T,hQ,hB,ha,hβ,hT,m,c⟩

theorem check_positive_pool (h : ∀ q, V.mem q Q ↔ PosRat V.toSets q)
    (q : (𝓔).obj) : (𝓔).mem q (ι Q) ↔ PosRat (𝓔).toSets q := by
  apply (old_members P gen Q q).trans
  constructor
  · rintro ⟨u,m,rfl⟩
    exact carry_positive P gen ((h _).mp m)
  intro pq
  obtain ⟨r,pr,e⟩ := positive_from_ground P gen pq
  exact ⟨r,(h _).mpr pr,e⟩

/-- The same hereditary name realizes the image on every generic.
The equality below holds even for a name which is not a cut. -/
theorem normal_name_value (name : NormalName P τ σ) :
    Phi 𝓔 (gen.name τ) (gen.name σ) := by
  obtain ⟨Q,B,a,β,T,hQ,hB,ha,hβ,_,_,code⟩ := name
  intro q
  apply (fixed_sub_value gen code q).trans
  have h := lift_holds 𝓔 (gen.name ∘ push τ (V.env β)) q
  change _ ↔ ∃ s, (𝓔).mem s (gen.name τ) ∧ (𝓔).atPair (gen.name β) s q at h
  apply (and_congr Iff.rfl h).trans
  rw [← check_eq P gen ha,← check_eq P gen hβ]
  have graph := check_thresholds P gen hB
  constructor
  · rintro ⟨_,s,m,l⟩
    exact ⟨s,m,(graph s q).mp l⟩
  rintro ⟨s,m,l⟩
  exact ⟨(check_positive_pool P gen hQ q).mpr l.valid.2.1,s,m,(graph s q).mpr l⟩

theorem normal_name_cut (name : NormalName P τ σ) (valid : SignedCut 𝓔 (gen.name τ)) :
    Normalized 𝓔 (gen.name σ) ∧ Psi 𝓔 (gen.name σ) (gen.name τ) :=
  ⟨phi_normalized valid (normal_name_value P gen name),
   psi_phi valid (normal_name_value P gen name)⟩

end
end IU11122

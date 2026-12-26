import Borel843
import Uniform843

/-!
Invariants and Universality, §8.4.3, cmp:lem:posbound.
The designated fair law is only required on the internal Borel sets.
Every subset of Y, every map, and every test is an object of M.
-/
open IU823FO IU16410
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}} {m μ ρ q τ Y : M.obj}
set_option maxRecDepth 5200
set_option maxHeartbeats 2100000
open IU842 (G sub law mass prob allY bor completion inverseImage completed)

def BorelProbability (M : Model.{u}) (μ : M.obj) :=
  prob M.empty M.omega (bor M.omega (C M)) (C M) μ

def FairProbability (M : Model.{u}) (μ : M.obj) :=
  BorelProbability M μ ∧ FairCyl M μ

theorem completed_probability (ad : AD M) (p : BorelProbability M μ) :
    ∃ m, prob M.empty M.omega (allY (C M)) (C M) m ∧
      completion M.empty M.omega (C M) μ m := by
  let Z := sameZF M
  obtain ⟨m,cm⟩ := Z.completedLaw (sameAD ad) (M.power_spec M.omega) p.1
  obtain ⟨v,ov,cv⟩ := p.2
  exact ⟨m,⟨cm.1,v,ov,Z.completionBorel p.1 cm cv⟩,cm⟩

theorem cylinder_borel {a i x : M.obj} (ni : M.mem i M.omega)
    (ca : IU842.cyl (C M) i x a) : bor M.omega (C M) a := by
  obtain ⟨b,cb,_,kb⟩ := (sameZF M).clopenCyl x ni (C M)
  exact (sameZF M).cylUnique cb ca ▸ (sameZF M).compactBorel kb

theorem completion_value (p : BorelProbability M μ) (cm : completion M.empty M.omega (C M) μ m)
    {a : M.obj} (da : bor M.omega (C M) a) : mass (sameZF M) m a = mass (sameZF M) μ a :=
  IU842.Mass.ext ((sameZF M).valMass cm.1
    ((sameZF M).completionBorel p.1 cm ((sameZF M).atMass p.1 da)))

theorem coin_complete (ad : AD M) (fair : FairProbability M μ) :
    ∃ m, Coin M m ∧ completion M.empty M.omega (C M) μ m := by
  obtain ⟨m,pm,cm⟩ := completed_probability ad fair.1
  refine ⟨m,⟨pm,uniform_of_cyl pm.1 ?_⟩,cm⟩
  intro n x a xc ca
  exact (completion_value fair.1 cm (cylinder_borel n.ok ca)).trans (fair.2 n x a xc ca)

theorem section_open {U t B : M.obj} (op : SquareOpen M U) (tc : M.mem t (C M))
    (hB : ∀ r, M.mem r B ↔ M.atPair U r t) : IU842.opens M.omega (C M) B := by
  constructor
  · intro r rb
    obtain ⟨x,y,hx,_,eq⟩ := op.1 _ ((hB r).mp rb)
    exact (op_inj (M:=M) eq).1.symm ▸ hx
  intro r rb
  obtain ⟨i,hi⟩ := op.2 r t ((hB _).mp rb)
  exact ⟨i.v,i.ok,fun x xc ag => (hB _).mpr (hi x t xc tc ag (.refl _ _))⟩

theorem raw_complete (p : BorelProbability M μ) (cm : completion M.empty M.omega (C M) μ m)
    (raw : NoRawHit M μ q τ) : NoRawHit M m q τ := by
  intro F hf
  have test : RawTest M μ F := by
    refine ⟨hf.1,?_⟩
    intro i U iu t tc
    obtain ⟨B,hB,le⟩ := hf.2 i U iu t tc
    have op := section_open (hf.1.typed iu).2 tc hB
    rw [completion_value p cm (open_bor op)] at le
    exact ⟨B,hB,le⟩
  obtain ⟨Z,zc,zv,ok⟩ := raw F test
  exact ⟨Z,zc,(sameZF M).completionBorel p.1 cm zv,ok⟩

/-- Exact internal inverse transform for an arbitrary Borel probability,
including atoms. The final equivalence ranges over all internal events. -/
theorem sample_borel_probability (ad : AD M) (hm : Coin M m) (p : BorelProbability M ρ) :
    ∃ s, BorelMap M.omega (C M) s ∧ PrefixLaw M s m ρ ∧
      ∀ a b r, sub a (C M) → inverseImage s a b →
        (completed M.empty ρ a r ↔ G m b r) := by
  let Z := sameZF M
  obtain ⟨ν,pν,cm⟩ := completed_probability ad p
  obtain ⟨s,sample⟩ := sampler_graph Z (M.power_spec M.omega) m ν
  have hs := (maps842 _ _ _).mp sample.1
  have eq : PrefixLaw M s m ρ := by
    intro i x a b r ni ca ab ar
    have v := (cylinder_exact Z (M.power_spec M.omega) hm.1 (fine_coin hm)
      pν sample ni ca ab).2
    have mb := Z.atMass hm.1.1 (IU842.ZF.invSub sample.1 ab)
    rw [v,Z.valMass cm.1 (Z.completionBorel p.1 cm ar)] at mb
    exact mb
  exact ⟨s,borel_sampler hm pν sample,eq,fun _ _ _ ac ab => completed_event ad hs hm p.1 eq ac ab⟩

theorem completed_bounding (M : Model.{u}) : Bounding M := by
  intro ad m hm Y q τ hq hc p raw A g _ _
  have rep := no_raw_hit_represents ad hm hq hc p raw
  obtain ⟨ρ,pρ,read⟩ := raw_probability ad hq p rep
  obtain ⟨s,bs,eq,_⟩ := sample_borel_probability ad hm pρ
  exact bound_via_sampler ad hq hc p.1 hm pρ.1 read ((maps842 _ _ _).mp bs.1) eq A g

/-- Bounding on a set of full classes (Lemma 8.4.3). -/
theorem printed_bounding_8_4_3 :
    ∀ (M : Model.{u}), AD M → ∀ μ, FairProbability M μ → ∀ Y q τ,
      Maps M (C M) Y q → IU842.ontoCount M.omega Y q →
      prob M.empty M.omega (allY Y) Y τ → NoRawHit M μ q τ →
      ∀ A g, M.sub A (C M) → ContinuousOn M A g → BoundedClasses M q τ A g := by
  intro M ad μ fair Y q τ hq hc p raw
  obtain ⟨m,hm,cm⟩ := coin_complete ad fair
  exact completed_bounding M ad m hm Y q τ hq hc p (raw_complete fair.1 cm raw)
end IU843FO

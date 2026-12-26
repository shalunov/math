import MixedReceiver
import MixedGateAPI

/-! D₂ and the spectrum on one and the same mixed product.
The isolated order is identified by equality of the factor, hence
the projection is literally evaluation followed by equality transport. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual
open SparseSpectrum MixedSupport MixedSupport.Gate
open DeltaCount (Stage)
variable {κ ν : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
  {d : ∀ i, Factor (A.ν i)}
  {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

def transport {D E : Factor ν} (h : D = E) : D.carrier ≃o E.carrier := by
  subst E
  exact OrderIso.refl _

def atSite (d : ∀ i, Factor (A.ν i)) (i : Index κ)
    {D : Factor (A.ν i)} (e : d i = D) : Projection (ProductOrder d) D.carrier :=
  letI : ∀ j, Nonempty (d j).carrier := fun j => (d j).nonempty
  (coordinate (fun j => (d j).carrier) i).comp (ofOrderIso (transport e))

/-- At every outer cut containing a site, the pulled guest is supported
there. The guest is also fixed at every later inner prefix. Projecting
back to the proper prefix recovers the very same original Boolean bit. -/
theorem nested_fixed {i : Index κ} {D : Factor (A.ν i)} (e : d i = D)
    {Y : Type u} [Preorder Y] (π : Projection D.carrier Y)
    (a : PosetRO Y) :
    letI : ∀ j, Nonempty (d j).carrier := fun j => (d j).nonempty
    let f := (atSite d i e).comp π
    f.project (f.pull a) = a ∧ f.saturate (f.pull a) = f.pull a ∧
      ∀ I : Set (Index κ), i ∈ I →
        (MixedSupport.restrict (fun j => (d j).carrier) I).saturate (f.pull a) = f.pull a := by
  let : ∀ j, Nonempty (d j).carrier := fun j => (d j).nonempty
  let f := (atSite d i e).comp π
  refine ⟨f.project_pull a,(f.supported_iff_fixed _).mp (f.supported_pull _),?_⟩
  intro I hi
  apply (Projection.supported_iff_fixed _ _).mp
  intro p q hpq
  rw [f.read_condition,f.read_condition]
  have he : p i = q i := congrFun hpq ⟨i,hi⟩
  change condition (π.read ((transport e) (p i))) ≤ a ↔
    condition (π.read ((transport e) (q i))) ≤ a
  rw [he]

/-- The same continuation as in OnSites. If the owner exposes its two
hull membership fields, all actual cuts have original source witnesses.
The factor identity and all station-independent assertions are retained
before using that local input. -/
def GateConclusions (A : GroundScale κ 0) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) : Prop :=
  ∀ i ∉ S,
    let ν := A.ν i
    let η := succ (succ ν)
    ∃ (pre : IU1635.Preparation (succ ν) η ν) (g : IU1635.Gates η ν)
      (sz : g.Size) (cc : g.CC)
      (e : d i = fullFactor (block_hyp (A.regular i) gch) pre g sz cc),
      g.Signed ∧ g.Closed ∧ IU1635.Universal g.Full (succ ν) g.host ∧
      IU1635.Powers g.Full (succ ν) η ν ∧
      IU1635.Guesses g.Full (succ ν) ν (IU1635.ladderSet (succ ν) ν) ∧
      ∀ F : Realization g,
        let π : Projection (ProductOrder d) g.Full := atSite d i e
        (∀ t x y,
          let f := π.comp (before (A.regular i) g t)
          let b := checkedGraphRead (succ ν).ord (succ ν).ord (f.name (F.guest t)) x y
          f.project b = F.bit t x y ∧ f.saturate b = b ∧
          ∀ j (h : t ≤ j),
            f.name (F.guest t) = (π.comp (before (A.regular i) g j)).name
              ((between (A.regular i) g h).name (F.guest t))) ∧
        (Captures F → ∀ (I : Set (Stage η)) (hI : IsLowerSet I) (p : ProductOrder d),
          ∃ q ≤ p, Witnesses F (read g hI (π.read q)) ∧
            ∀ t ∈ upperBounds I, slice t (π.read q).val.2 = slice t (π.read p).val.2)

theorem OnSites.gate_conclusions (s : OnSites A S gch d) (hκ : κ.IsSingular) :
    GateConclusions A S gch d := by
  intro i hi
  obtain ⟨pre,_,_,hg⟩ := s i
  obtain ⟨g,sz,cc,sg,cl,hu,pw,gu,e⟩ := hg hi
  refine ⟨pre,g,sz,cc,e,sg,cl,hu,pw,gu,?_⟩
  intro F
  let π : Projection (ProductOrder d) g.Full := atSite d i e
  constructor
  · intro t x y
    let f := π.comp (before (A.regular i) g t)
    dsimp only [checkedGraphRead]
    rw [Projection.name_edge]
    refine ⟨f.project_pull _,(f.supported_iff_fixed _).mp (f.supported_pull _),?_⟩
    intro j h
    exact (π.name_comp (before (A.regular i) g t) (F.guest t)).trans ((congrArg π.name
      (before_name g (A.regular i) h (F.guest t))).trans (π.name_comp (before (A.regular i) g j)
        ((between (A.regular i) g h).name (F.guest t))).symm)
  · intro cap I hI p
    have hδ : ℵ₀ ≤ κ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le))
    exact lifted_stages (A.regular i) (hδ.trans_lt (A.width i)) (fun a ha _ => gch a ha)
      cc F cap π p hI

/-- Joint receiver. The block owner can discharge the local input once
per site. GateConclusions keeps the additional strict-cut dependency
visible inside its own implication. -/
theorem receive_same_sites
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ))
    (blocks : ∀ i, IU1635.LockedBlock (succ (ν i)) (succ (succ (ν i))) (ν i)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d := by
  obtain ⟨A,e,d,s,pr,det⟩ := receive_prescribed gch hκ ν reg below cof first space S blocks
  exact ⟨A,e,d,s,pr,det,s.gate_conclusions hκ⟩

#check receive_same_sites
#print axioms nested_fixed
#print axioms OnSites.gate_conclusions
#print axioms receive_same_sites
end MixedBV

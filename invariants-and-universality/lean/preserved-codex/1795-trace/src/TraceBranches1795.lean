import TraceObstruction1795

/-! Instantiate the comparisons on the public generic filters, retaining
the same projected filter and quotient in each case. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension IU1632 IU1637Cohen EastonBV EastonBV.Name
open scoped Ordinal
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

/-- The discrepancy already occurs for a single ordinary decoder whose
outputs all belong to the represented reals. A graph for its list and
graphs for all successful labelings cannot both be available. -/
theorem Slice.graphObstruction (s : Slice G κ θ) (hm : M.Countable)
    {I : Type u} [Fintype I] [Nontrivial I] {X : I → Type u}
    (h : InterpretedFaces G κ θ X) :
    ∃ D : Rule M κ I, (∀ t, ∃ a : ImagePower G ℵ₀, a.val = D t) ∧
      (∀ T : Tuple (Axes X M) → RealSet M, (∀ x, ∃ a : ImagePower G ℵ₀, a.val = T x) →
        ReadsFaces (Axes X M) (size M κ) D T) ∧
      ¬ (Listed G κ (fun _ : PUnit.{u+1} => D) ∧ LabelGraphs X G κ) := by
  obtain ⟨e⟩ : Nonempty (Color (size M κ) ≃ ImagePower G ℵ₀) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans (realSize s.model s.conclusion).symm)
  obtain ⟨d,hd⟩ := oneDecoder (X := Axes X M) (s.infinite.trans s.le)
    (fun i => indexSize (X i) hm)
  let D : Rule M κ I := fun t => (e (d t)).val
  have cov (T : Tuple (Axes X M) → RealSet M)
      (ht : ∀ x, ∃ a : ImagePower G ℵ₀, a.val = T x) :
      ReadsFaces (Axes X M) (size M κ) D T := by
    choose a ha using ht
    obtain ⟨f,hf⟩ := hd (fun x => e.symm (a x))
    refine ⟨f,fun x => ?_⟩
    exact (congrArg Subtype.val (e.eq_symm_apply.mp (hf x))).trans (ha x)
  refine ⟨D,fun t => ⟨e (d t),rfl⟩,cov,?_⟩
  rintro ⟨list,labels⟩
  obtain ⟨T,ht,miss⟩ := counterexample X h list
  obtain ⟨f,hf⟩ := cov T ht
  exact miss PUnit.unit f hf (labels f)

/-- Retain all Cohen conclusions, including the bits, the initial ordinals
and the named power bound, on the filter supplying the new comparison. -/
def CohenSlices (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Add κ))) ∧
    ∀ H : FilterOn M (Add κ), ∃ G : Generic M (CohenAlgebra κ),
      Projects (regular (Add κ)) H G ∧ Slice G κ θ ∧
      (∀ i : Color κ, ∀ n : N, In G (checked _ n)
        (Power.bits (κ := ℵ₀) (fun j => bit ℵ₀ (i,j))) ↔
        ∃ p ∈ H.carrier, ((i,n),true) ∈ p.graph) ∧
      (∀ μ : Cardinal.{u}, Own M μ → ℵ₀ < μ → Initial G μ) ∧
      Initial G θ ∧ InternalSize G (Cantor _) κ ∧ PowerSize G ℵ₀ κ ∧
      (ExternalGraphs G κ θ → IU179.Ordinary1795 (size M κ) (size M θ))

def GeneralSlices (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Positive B))) ∧
    ∀ H : FilterOn M (Positive B), ∃ G : Generic M B,
      Projects (positive B) H G ∧ Model G κ θ ∧
      (InternalSize G (Cantor B) κ → Slice G κ θ ∧
        (ExternalGraphs G κ θ → IU179.Ordinary1795 (size M κ) (size M θ)))

theorem extendCohen (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (e : theta κ.ord.cof = θ) (donor : CohenCase κ θ) : CohenSlices κ θ := by
  subst θ
  filter_upwards [donor,slice (cohen_transfer hs hc) hk hs hc] with M d lift
  refine ⟨d.1,fun H => ?_⟩
  obtain ⟨G,hg,m,bitEq,init,it,hr,pr,c⟩ := d.2 H
  have s := lift G m hr c
  exact ⟨G,hg,s,bitEq,init,it,hr,pr,fun h => s.assembly h⟩

theorem extendGeneral (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hp : #(Index B (Color κ)) = κ) (donor : ArbitraryCase B κ (theta κ.ord.cof)) :
    GeneralSlices B κ (theta κ.ord.cof) := by
  filter_upwards [donor,slice (result_of_count hk.aleph0_le hp) hk hs hc] with M d lift
  refine ⟨d.1,fun H => ?_⟩
  obtain ⟨G,hg,m,f⟩ := d.2 H
  refine ⟨G,hg,m,fun hr => ?_⟩
  have s := lift G m hr (f hr)
  exact ⟨s,fun h => s.assembly h⟩

/-- Both exact §17.9.4 branches with the conditional ordinary adapter.
This is a statement on generic quotients of fragments only. -/
theorem scopedBranches :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenSlices (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        GeneralSlices B κ (theta κ.ord.cof)) ∧ CohenSlices κ (theta κ.ord.cof)) := by
  obtain ⟨jump,general⟩ := missing_face_tables_17_9_4.{u}
  constructor
  · intro hg
    obtain ⟨hk,hs,hc,e⟩ := gch_axes hg
    exact extendCohen hk hs hc e (jump hg)
  · intro k hk hs hc
    obtain ⟨branches,cohen⟩ := general k hk hs hc
    exact ⟨fun B _ hp => extendGeneral hk hs hc hp (branches B hp),
      extendCohen hk hs hc rfl cohen⟩

/-- An actual countable witness can be required to contain any given
countable set of parameters. The ordinary failures occur on this very G. -/
theorem countableWitness (d : CohenSlices κ θ) {a : Hull.{u}} (ha : a.Countable) :
    ∃ (M : Hull.{u}) (H : FilterOn M (Add κ)) (G : Generic M (CohenAlgebra κ)),
      a ⊆ M ∧ M.Countable ∧ Projects (regular (Add κ)) H G ∧
      Slice G κ θ ∧ InternalSize G (Cantor _) κ ∧
      size M κ < 𝔠 ∧ ¬ IU179.FaceNumbers (size M κ) (size M θ) ∧
      ¬ IU179.FaceNumbers 𝔠 (size M θ) := by
  obtain ⟨M,hm,sub,existsH,chosen⟩ := cofinal d ha
  obtain ⟨H⟩ := existsH hm
  obtain ⟨G,proj,s,_,_,_,real,_,_⟩ := chosen H
  obtain ⟨lt,_,_,no,no'⟩ := s.obstruction hm
  exact ⟨M,H,G,sub,hm,proj,s,real,lt,no,no'⟩

end IU1795

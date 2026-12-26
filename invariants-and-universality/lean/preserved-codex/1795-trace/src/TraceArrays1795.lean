import TraceLabels1795

/-! Only the ability to put ordinary decoder arrays into names remains
in this reduction. Arity domains are selected in the ground model. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
open scoped Ordinal
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

abbrev Arity := ULift.{u} {n : ℕ // 2 ≤ n}

def Prepared (G : Generic M B) (κ θ : Cardinal.{u}) (D : Arity.{u} → Type u) : Prop :=
  ∀ n, ∃ (_ : Fintype (D n)) (_ : Nontrivial (D n)) (X : D n → Type u),
    Fintype.card (D n) = n.down.val ∧ Ground X κ θ ∧ InterpretedFaces G κ θ X ∧
    (∀ i, #(Axes X M i) ≤ size M θ) ∧
    (ConstantBank G κ (D n) → CompletePower G ℵ₀ ∧ CompletePower G κ) ∧
    (CompletePower G κ → LabelGraphs X G κ)

theorem prepare (ht : IU1631.Result B κ) (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) :
    ∃ D : Arity.{u} → Type u, ∀ᶠ M in club, ∀ G : Generic M B,
      InternalSize G (Cantor B) κ → Prepared G κ (theta κ.ord.cof) D := by
  let t := theta κ.ord.cof
  have hb : ℵ₀ ≤ t := hc.le.trans (mu_le_theta _)
  have hlt : t < κ := theta_lt hk hs hc
  choose D hD using fun n : Arity.{u} => ground_faces hk hs hc n.down.val n.down.property
  refine ⟨D,?_⟩
  have h : ∀ᶠ M in club, ∀ n : Arity.{u}, ∀ G : Generic M B, Size G (Cantor B) κ →
      ∃ (_ : Fintype (D n)) (_ : Nontrivial (D n)) (X : D n → Type u),
        Fintype.card (D n) = n.down.val ∧ Ground X κ t ∧ InterpretedFaces G κ t X ∧
        (∀ i, #(Axes X M i) ≤ size M t) ∧
        (ConstantBank G κ (D n) → CompletePower G ℵ₀ ∧ CompletePower G κ) ∧
        (CompletePower G κ → LabelGraphs X G κ) := by
    apply each
    intro n
    obtain ⟨fi,nt,X,card,g⟩ := hD n
    have bounds : ∀ᶠ M in club, ∀ i, #(Axes X M i) ≤ size M t :=
      each _ fun i => traceMono ((g.axes i).le.trans_eq (mk_ord_toType t).symm)
    filter_upwards [bounds,interpreted hk.aleph0_le ht hb hlt g,
      powersFromConstants (B := B) (D n) hk.aleph0_le,
      labelsFromPower (B := B) (θ := t) X hk.aleph0_le
        (fun i => (g.axes i).le.trans hlt.le)] with M bound interp power label G real
    exact ⟨fi,nt,X,card,g,interp G real,bound,power G,label G (interp G real)⟩
  filter_upwards [h,internal_size (Cantor B) κ] with M ha hr G real n
  exact ha n G ((hr G).mp real)

/-- Club-local scope, including the failure of even constant-array
representation for each of the chosen arities in countable fragments. -/
def ArrayBridge (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  ∃ D : Arity.{u} → Type u, ∀ᶠ M in club, ∀ G : Generic M B,
    Model G κ θ → InternalSize G (Cantor B) κ → Conclusion G κ θ →
      Prepared G κ θ D ∧
      (M.Countable → ∀ n, ¬ ConstantBank G κ (D n)) ∧
      ((∀ n, BankGraphs G κ (D n)) →
        size M κ = 𝔠 ∧ size M (2 ^ κ) = 2 ^ size M κ ∧
        IU179.FaceNumbers (size M κ) (size M θ) ∧
        IU179.Ordinary1795 (size M κ) (size M θ))

theorem arrayBridge (ht : IU1631.Result B κ) (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) : ArrayBridge B κ (theta κ.ord.cof) := by
  obtain ⟨D,ready⟩ := prepare ht hk hs hc
  refine ⟨D,?_⟩
  filter_upwards [ready,slice ht hk hs hc,constantCut κ] with M r sc cut G m hr c
  have s := sc G m hr c
  have p := r G hr
  refine ⟨p,?_,?_⟩
  · intro hm n bank
    obtain ⟨_,_,_,_,_,_,_,powers,_⟩ := p n
    exact (s.obstruction hm).2.2.1 (powers bank).2
  · intro banks
    let two : Arity.{u} := ⟨⟨2,le_rfl⟩⟩
    obtain ⟨_,_,_,_,_,_,_,powers,_⟩ := p two
    obtain ⟨reals,subsets⟩ := powers ((banks two).constants cut)
    have eq := traceContinuum m c reals
    have power := tracePower m c subsets
    have tag : IU179.TaggedOmission (size M κ) (size M (theta κ.ord.cof)) (RealSet M) := by
      intro n hn
      let j : Arity.{u} := ⟨⟨n,hn⟩⟩
      obtain ⟨_,_,X,card,_,interp,bounds,_,labels⟩ := p j
      refine ⟨D j,Axes X M,(mk_fintype _).trans (congrArg Nat.cast card),bounds,?_⟩
      intro J hJ F
      exact taggedAt X interp s.segments (banks j) (labels subsets) F (hJ.trans_eq power.symm)
    have rs : #(RealSet M) = size M κ := by
      rw [RealSet,mk_set,show #(Trace M N) = ℵ₀ from omegaSize m,two_power_aleph0,eq]
    have faces := (tag.lower rs).toNumbers (s.infinite.trans s.le) s.le
    exact ⟨eq,power,faces,IU179.ordinary1795 eq faces s.le⟩

/-- No representation premise is supplied to the outer branches.
The conditional inside ArrayBridge is not an assertion of extension truth. -/
theorem arrays1795 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenSlices (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω) ∧
      ArrayBridge (CohenAlgebra (ℵ_ ω₁ : Cardinal.{u})) (ℵ_ ω₁) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        GeneralSlices B κ (theta κ.ord.cof) ∧ ArrayBridge B κ (theta κ.ord.cof)) ∧
      CohenSlices κ (theta κ.ord.cof) ∧ ArrayBridge (CohenAlgebra κ) κ (theta κ.ord.cof)) := by
  obtain ⟨jump,general⟩ := scopedBranches.{u}
  constructor
  · intro hg
    obtain ⟨hk,hs,hc,e⟩ := gch_axes hg
    exact ⟨jump hg,e ▸ arrayBridge (cohen_transfer hs hc) hk hs hc⟩
  · intro k hk hs hc
    obtain ⟨all,cohen⟩ := general k hk hs hc
    exact ⟨fun B _ hp => ⟨all B hp,arrayBridge (result_of_count hk.aleph0_le hp) hk hs hc⟩,
      cohen,arrayBridge (cohen_transfer hs hc) hk hs hc⟩

end IU1795

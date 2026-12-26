import TraceBanks1795

/-! Simultaneous finite arities, using the same M, G and bound roster.
The ordinary assembly below is conditional on the stated function-space
and power-object comparisons. They are not fields of the donor. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

/-- Use witnesses for which the inclusions of the axes into the *same*
bound roster are preserved on traces. -/
def Traced (G : Generic M B) (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
    (X : I → Type u), Fintype.card I = n ∧ Ground X κ θ ∧
      InterpretedFaces G κ θ X ∧ ∀ i, #(Axes X M i) ≤ size M θ

/-- Restrict ordinary injections of the donor axes, with countably many
arity requirements imposed before choosing the generic. -/
theorem traced (ht : IU1631.Result B κ) (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) :
    ∀ᶠ M in club, ∀ G : Generic M B, InternalSize G (Cantor B) κ →
      Traced G κ (theta κ.ord.cof) := by
  let t := theta κ.ord.cof
  have h : ∀ᶠ M in club, ∀ a : ULift.{u} ℕ, 2 ≤ a.down →
      ∀ G : Generic M B, Size G (Cantor B) κ →
        ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
          Fintype.card I = a.down ∧ Ground X κ t ∧ InterpretedFaces G κ t X ∧
          ∀ i, #(Axes X M i) ≤ size M t := by
    apply each
    intro a
    by_cases ha : 2 ≤ a.down
    · obtain ⟨I,fi,nt,X,card,g⟩ := ground_faces hk hs hc _ ha
      have bounds : ∀ᶠ M in club, ∀ i, #(Axes X M i) ≤ size M t :=
        each _ fun i => traceMono ((g.axes i).le.trans_eq (mk_ord_toType t).symm)
      filter_upwards [bounds, interpreted hk.aleph0_le ht
        (hc.le.trans (mu_le_theta _)) (theta_lt hk hs hc) g] with M hb hi _ G hr
      exact ⟨I,fi,nt,X,card,g,hi G hr,hb⟩
    · exact Eventually.of_forall fun _ he => (ha he).elim
  filter_upwards [h,internal_size (Cantor B) κ] with M hx hi G hr n hn
  exact hx ⟨n⟩ hn G ((hi G).mp hr)

structure Slice (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  model : Model G κ θ
  conclusion : Conclusion G κ θ
  segments : Segments M (2 ^ κ)
  axes : Traced G κ θ
  infinite : ℵ₀ ≤ size M θ
  le : size M θ ≤ size M κ

theorem slice (ht : IU1631.Result B κ) (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) :
    ∀ᶠ M in club, ∀ G : Generic M B, Model G κ (theta κ.ord.cof) →
      InternalSize G (Cantor B) κ → Conclusion G κ (theta κ.ord.cof) →
        Slice G κ (theta κ.ord.cof) := by
  filter_upwards [segments (2 ^ κ), traced ht hk hs hc,
    traceCardMono (hc.le.trans (mu_le_theta _)),
    traceCardMono (theta_lt hk hs hc).le] with M seg ta lb ub G m r c
  exact ⟨m,c,seg,ta G r, (omegaSize m).symm.le.trans lb,ub⟩

/-- The additional conditions are about subsets and graph representation
only. In particular there is no cardinal minimum or omission assumption. -/
structure ExternalGraphs (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  reals : CompletePower G ℵ₀
  subsets : CompletePower G κ
  functions : ∀ (I : Type u) [Fintype I] [Nontrivial I] (X : I → Type u),
    Ground X κ θ → InterpretedFaces G κ θ X →
    (∀ i, #(Axes X M i) ≤ size M θ) → BankGraphs G κ I ∧ LabelGraphs X G κ

theorem Slice.tagged (s : Slice G κ θ) (h : ExternalGraphs G κ θ) :
    IU179.TaggedOmission (size M κ) (size M θ) (RealSet M) := by
  intro n hn
  obtain ⟨I,_,_,X,card,g,interp,bounds⟩ := s.axes n hn
  obtain ⟨banks,labels⟩ := h.functions I X g interp bounds
  refine ⟨I,Axes X M,(mk_fintype I).trans (congrArg Nat.cast card),bounds,?_⟩
  intro J hj D
  exact taggedAt X interp s.segments banks labels D
    (hj.trans_eq (tracePower s.model s.conclusion h.subsets).symm)

/-- Verify both ordinary inputs before invoking the original consumer. -/
theorem Slice.inputs (s : Slice G κ θ) (h : ExternalGraphs G κ θ) :
    size M κ = 𝔠 ∧ IU179.FaceNumbers (size M κ) (size M θ) := by
  have eq := traceContinuum s.model s.conclusion h.reals
  have hr : #(RealSet M) = size M κ := by
    rw [RealSet,mk_set,show #(Trace M N) = ℵ₀ from omegaSize s.model,two_power_aleph0,eq]
  exact ⟨eq,(IU179.faceNumbers_iff_tagged (s.infinite.trans s.le) s.le hr).mpr (s.tagged h)⟩

theorem Slice.assembly (s : Slice G κ θ) (h : ExternalGraphs G κ θ) :
    IU179.Ordinary1795 (size M κ) (size M θ) := by
  obtain ⟨hc,faces⟩ := s.inputs h
  exact IU179.ordinary1795 hc faces s.le

/-- Guest conclusion alone, via the original preserved theorem. -/
theorem Slice.guests (s : Slice G κ θ) (h : ExternalGraphs G κ θ)
    {J : Type u} (H : J → Type u) [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
    [∀ j, IsTopologicalGroup (H j)] [∀ j, T2Space (H j)]
    (hj : #J < 2 ^ size M κ) (hw : ∀ j, IU179.WeightAtMost (H j) (size M κ))
    (hb : ∀ j, TopologicalSpace.MetrizableSpace (H j) ∨ IU179.HasInvBase (H j)) :
    IU179.Guests1795 H (size M θ) :=
  IU179.printedOfFaceNumbers (s.inputs h).1 (s.inputs h).2 H hj hw hb

end IU1795

import IU11122NamedSymbolStrings

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {k j x b μ S β γ z C I C₀ f h bits T t m r i : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

variable {W A N E' U D : V.obj}

/-- Read every position of the original roster using the same lookup.
The active branch uses the checked application of D at a and the
checked symbol row N(a). The empty branch never applies a dummy list. -/
theorem retained_position_lookup {S' β' array : (𝓔).obj} (sym : Symbols V k S z)
    (res : IndexRestriction V k z C I C₀ f h)
    (rows : RetainedRosters V k S z W A N E' I C₀ h U D)
    (nb : NamedBits fair P gen array)
    (hs : ∀ t, (𝓔).mem t S' ↔ SignedCut 𝓔 t) (rb : Rays 𝓔 S' β') :
    ∃ γ' out, NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out ∧
      (k ≠ V.empty → ∀ a, V.mem a E' → ∀ n, (𝓔).mem n (𝓔).omega →
        let t := (𝓔).app (ι (V.app N a)) n
        let i := (𝓔).app ((𝓔).app (ι D) (ι a)) n
        (𝓔).mem t S' ∧ (𝓔).mem t (ι C₀) ∧ (𝓔).mem i (ι I) ∧
        (𝓔).app (ι h) t = i ∧
        ∀ m, (𝓔).mem m ((𝓔).app out t) ↔
          (𝓔).mem m (𝓔).omega ∧ (𝓔).app array ((𝓔).ordered i m) = (𝓔).one) ∧
      (k = V.empty → ∀ a, V.mem a E' →
        (𝓔).app (ι D) (ι a) = (𝓔).empty ∧
        ∀ n, (𝓔).mem n (𝓔).omega →
          let t := (𝓔).app (ι (V.app N a)) n
          (𝓔).mem t S' ∧ ZeroCut 𝓔 t ∧ (𝓔).app out t = (𝓔).empty) := by
  obtain ⟨γ',out,read⟩ := retained_symbol_lookup fair P gen sym res nb hs rb
  refine ⟨γ',out,read,?_,?_⟩
  · intro ne a ma n mn
    obtain ⟨u,mu,rfl⟩ := (old_members P gen V.omega _).mp mn
    obtain ⟨ml,active⟩ := rows.active ne a ma
    obtain ⟨mi,_,eq,_⟩ := active u mu
    have mrow := (rows.stored a ma).2.1.1
    obtain ⟨st,ct,it,bit⟩ := read.old _ mi
    dsimp only
    rw [check_app P gen mrow mu,check_app P gen rows.family ma,check_app P gen ml mu,eq]
    exact ⟨st,ct,(old_iff P gen _ _).mpr mi,it,bit⟩
  intro empty a ma
  obtain ⟨_,ec,dummy⟩ := rows.dummy empty
  obtain ⟨nil,zero⟩ := dummy a ma
  rw [check_app P gen rows.family ma,nil]
  refine ⟨rfl,?_⟩
  intro n mn
  obtain ⟨u,mu,rfl⟩ := (old_members P gen V.omega _).mp mn
  have mrow := (rows.stored a ma).2.1.1
  have st := (hs _).mpr (signedCut_check P gen ((sym.1 _).mp (mrow.2 _ mu).1))
  dsimp only
  rw [check_app P gen mrow mu]
  exact ⟨st,checked_zero_cut P gen (zero u mu),read.empty ec _ st⟩

end
end IU11122

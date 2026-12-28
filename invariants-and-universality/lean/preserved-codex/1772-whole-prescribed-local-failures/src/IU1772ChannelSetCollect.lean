import IU1772ChannelSetSelection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P Q : ZFSet.{u}}

theorem offer_table (W : Space M) (B : GroundZF M) (φ : Sentence)
    (h : Hyp M D L) (o : Digits O)
    (Pm : P ∈ M) (Qm : Q ∈ M) (Am : A ∈ M) (Om : O ∈ M) (Cm : C ∈ M) (nm : n ∈ M) (tm : t ∈ M) (Xm : X ∈ M) (Um : U ∈ M) (Hm : H ∈ M) (χm : χ ∈ M) (Vm : V ∈ M) (Jm : J ∈ M) (sm : s ∈ M) (Rm : R ∈ M) (Tm : T ∈ M) (B₀m : B₀ ∈ M)
    (em : e ∈ M) (om : Ω ∈ M) (idx : Indexed M (prod (prod t t) A))
    (all : ∀ x ∈ prod e Ω, ∃ Z ∈ M, Z ⊆ prod (prod t t) A ∧
      Offered W φ P Q A O C n t X U H χ V J s R T B₀ x Z) :
    ∃ S ∈ M, Catalogue W φ P Q A O C n t X U H χ V J s R T B₀ e Ω S := by
  have nm₀ : Params M num := fun i => W.down Om (o.mem i)
  have v := (((((((((((((((((nm₀).cons B₀m).cons Tm).cons Rm).cons sm).cons Jm).cons Vm).cons χm).cons Hm).cons Um).cons Xm).cons tm).cons nm).cons Cm).cons Om).cons Am).cons Qm).cons Pm
  have lab : labels (root M (push P (push Q (push A (push O (push C (push n (push t (push X (push U (push H (push χ (push V (push J (push s (push R (push T (push B₀ (num))))))))))))))))))) := fun i => parameter v (i+17)
  obtain ⟨Y,p⟩ := W.power idx.1
  exact choose_fibers W (W.prod em om) (Indexed.power W h idx p) p idx.1 v
    (Offered W φ P Q A O C n t X U H χ V J s R T B₀) (offeredTest W B φ lab.up.up
      (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up (parameter v 5).up.up (parameter v 6).up.up (parameter v 7).up.up (parameter v 8).up.up (parameter v 9).up.up (parameter v 10).up.up (parameter v 11).up.up (parameter v 12).up.up (parameter v 13).up.up (parameter v 14).up.up (parameter v 15).up.up (parameter v 16).up.up Slot.new.up Slot.new) all

theorem catalogue_at (W : Space M) (φ : Sentence) {U₀ : ZFSet.{u}}
    (b : IsFunc e U₀ B₀) (v : Catalogue W φ P Q A O C n t X U H χ V J s R T B₀ e Ω S)
    (je : j ∈ e) (k : pair j K ∈ B₀) (dc : a ∈ Ω) :
    ∃ Z ∈ M, Z = fiber (prod (prod t t) A) S (pair j a) ∧
      Ticket W φ P Q A O C n t X U H χ V J s R T j K a Z := by
  obtain ⟨Z,m,r,u⟩ := v.2 _ (pair_mem_prod.mpr ⟨je,dc⟩)
  obtain ⟨_,_,Y,_,i,q⟩ := split_iff.mp u
  have y := (b.2 _ je).unique i k
  subst Y
  exact ⟨Z,m,r,q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end

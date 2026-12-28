import IU1772SiteFamilyLocation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Family (W : Space M) (φ : Sentence) (I L V T E U A R O C F : ZFSet.{u}) :=
  ∀ i ∈ I, ∃ Y ∈ M, ∃ Z ∈ M, pair i (pair Y Z) ∈ F ∧
    Location W φ L V T E U A R O C i Y Z ∧
    ∀ q, pair i q ∈ F → q = pair Y Z

theorem select_family (W : Space M) (B : GroundZF M) (φ : Sentence)
    (im : I ∈ M) (Lm : L ∈ M) (Vm : V ∈ M) (Tm : T ∈ M) (Em : E ∈ M) (Um : U ∈ M) (Am : A ∈ M) (Rm : R ∈ M) (Om : O ∈ M) (Cm : C ∈ M)
    (o : Digits O) (ib : Indexed M K)
    (all : ∀ i ∈ I, ∃ Y ∈ M, ∃ Z ∈ M, pair Y Z ∈ K ∧ Location W φ L V T E U A R O C i Y Z) :
    ∃ F ∈ M, IsFunc I K F ∧ Family W φ I L V T E U A R O C F := by
  have nm₀ : Params M num := fun i => W.down Om (o.mem i)
  have v := (((((((((nm₀).cons Cm).cons Om).cons Rm).cons Am).cons Um).cons Em).cons Tm).cons Vm).cons Lm
  have lab : labels (root M (push L (push V (push T (push E (push U (push A (push R (push O (push C (num))))))))))) := fun i => parameter v (i+9)
  let r (i x : ZFSet.{u}) := split M x (Location W φ L V T E U A R O C i)
  have rm := relation W im ib.1 v r
    (splitTest W (ctx := (root M _).more.more) Slot.new (fun w => Location W φ L V T E U A R O C w.2.1)
      (testLocation W B φ lab.up.up.up.up (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up (parameter v 5).up.up.up.up (parameter v 6).up.up.up.up (parameter v 7).up.up.up.up (parameter v 8).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new))
  have some : ∀ i ∈ I, ∃ k ∈ K, pair i k ∈ pairSep r I K := by
    intro i hi
    obtain ⟨Y,m,Z,h,k,l⟩ := all i hi
    exact ⟨_,k,rel_pair.mpr ⟨hi,k,split_iff.mpr ⟨m,h,l⟩⟩⟩
  obtain ⟨F,fm,fn,f⟩ := selected_fn W im ib rm some
  refine ⟨F,fm,fn,?_⟩
  intro i hi
  obtain ⟨x,ix,u⟩ := fn.2 i hi
  obtain ⟨Y,m,Z,h,rfl,l⟩ := (rel_pair.mp (f _ _ ix)).2.2
  exact ⟨Y,m,Z,h,ix,l,u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end

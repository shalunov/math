import IU1772HeadsKeys
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Sent (M F p i y : ZFSet.{u}) :=
  ∃ g ∈ M, pair i g ∈ F ∧ ∃ x ∈ M, pair i x ∈ p ∧ pair x y ∈ g

def Packing (M H Y F p q : ZFSet.{u}) :=
  ∀ i ∈ H, ∀ y ∈ Y, pair i y ∈ q ↔ Sent M F p i y

section
variable {B : Type (u+1)} {ctx : Env M B} {X₁ X₂ X₃ X₄ : B → ZFSet.{u}}
variable (W : Space M)
include W in
def sentTest (f₁ : Slot ctx X₁) (p₁ : Slot ctx X₂) (i₁ : Slot ctx X₃) (y₁ : Slot ctx X₄) :
    Test ctx (fun v => Sent M (X₁ v) (X₂ v) (X₃ v) (X₄ v)) :=
  ((Test.edge W i₁.up Slot.new f₁.up).and
    ((Test.edge W i₁.up.up Slot.new p₁.up.up).and (Test.edge W Slot.new y₁.up.up Slot.new.up)).ex).ex
end

theorem sent_iff (W : Space M) (p₀ : Valid M H U A p)
    (hi : i ∈ H) (gm : g ∈ M) (k : ∀ x, pair i x ∈ F ↔ x = g)
    (r : pair i x ∈ p) : Sent M F p i y ↔ pair x y ∈ g := by
  constructor
  · rintro ⟨a,_,b,u,_,v,e⟩
    rwa [(k _).mp b,(p₀.2.1.2 _ hi).unique v r] at e
  intro m
  exact ⟨g,gm,(k _).mpr rfl,_,edge_right W p₀.1 r,r,m⟩

variable (b₀ : Bank M H U A R)
include b₀ in
theorem pack (keys₀ : Keys M H U A Y F) (ym : Y ∈ M) (p₀ : Valid M H U A p) :
    ∃ q ∈ M, IsFunc H Y q ∧ Packing M H Y F p q := by
  have W := b₀.space
  let q := pairSep (Sent M F p) H Y
  have v := two keys₀.1 p₀.1
  have qm : q ∈ M := relation W b₀.dom ym v _ (sentTest W
    (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new)
  refine ⟨q,qm,⟨rel_sub,?_⟩,fun _ u _ w => rel_pair.trans
    ((and_iff_right u).trans (and_iff_right w))⟩
  intro i hi
  obtain ⟨g,gm,inj,k⟩ := keys₀.2 _ hi
  obtain ⟨x,m,r⟩ := p₀.valAt hi
  have a : x ∈ fiber U A i := fiber_iff.mpr ⟨m,p₀.2.2 r⟩
  obtain ⟨y,e,_⟩ := inj.1.2 _ a
  have z {y} := sent_iff (y := y) W p₀ hi gm k r
  exact ⟨y,rel_pair.mpr ⟨hi,(pair_mem_prod.mp (inj.1.1 e)).2,z.mpr e⟩,
    fun _ s => (inj.1.2 _ a).unique (z.mp (rel_pair.mp s).2.2) e⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end

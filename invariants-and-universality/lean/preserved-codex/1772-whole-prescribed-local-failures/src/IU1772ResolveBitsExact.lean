import IU1772BoardsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem under_vertex (u : Under p Z) (m : Vert p z) : z ∈ Z := by
  obtain ⟨p,f,rfl,v,b,rfl,a,c,rfl,k⟩ := m
  exact (field_pair.mp (field_pair.mp (field_pair.mp u).1)) _ k

theorem under_mark (u : Under p Z) (m : Mark p x) :
    Field x fun _ b => Field b fun _ z => z ∈ Z := by
  obtain ⟨p,f,rfl,k⟩ := m
  exact (field_pair.mp u).2 _ k

theorem gathered {A : Type (u+1)} {v : A → ZFSet.{u}}
    (shape : Shaped C) (m : p ∈ C)
    (a : ∀ z, Vert p z → ∃ i, Vert (v i) z)
    (b : ∀ z, Mark p z → ∃ i, Mark (v i) z) (u : ∀ i, Under (v i) Z) :
    Under p Z := by
  obtain ⟨q,r,y,f,rfl⟩ := shape _ m
  refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr ?_),?_⟩
  · intro z l
    obtain ⟨i,k⟩ := a _ (vertex.mpr l)
    exact under_vertex (u i) k
  intro z l
  obtain ⟨i,k⟩ := b _ (mark.mpr l)
  exact under_mark (u i) k

theorem low_exact (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N)
    (shape : Shaped Q.carrier) (cl : ExactClosed Q n) :
    ExactClosed (lowOrder W Q zm) n := by
  intro I hi v ev cmp
  let u (i) := Compact.old W Q zm (v i)
  have cmp' (i j) : Q.le (u i) (u j) ∨ Q.le (u j) (u i) :=
    (cmp i j).imp (low_le W Q zm _ _).mp (low_le W Q zm _ _).mp
  obtain ⟨q,l,a,b⟩ := cl _ hi u ev cmp'
  have low (i) : Under (u i).val Z := ((low_mem W Q zm _).mp (v i).property).2
  have z := gathered (v := fun i => (u i).val) shape q.property
    (fun x => (a x).mp) (fun x => (b x).mp) low
  let y : (lowOrder W Q zm).Conditions := ⟨_,(low_mem W Q zm _).mpr ⟨q.property,z⟩⟩
  exact ⟨y,fun i => (low_le W Q zm y (v i)).mpr (l i),a,b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end

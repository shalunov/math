import IU1772CompactProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def AtOffset (M n x g k : ZFSet.{u}) :=
  ∃ A ∈ M, SumDomain n x k A ∧ ∃ F ∈ M, Injects g A F ∧
    (∀ a ∈ A, ∃ i ∈ g, pair i a ∈ F) ∧ Signed.Increasing M g A F

theorem order_inclusion (ot : OrdinalSet t) (gt : g ∈ t) (ht : h ∈ t)
    (a : AtOffset M n x g j) (b : AtOffset M n x h k) (sub : j ⊆ k) : g ⊆ h := by
  obtain ⟨A,_,u,F,_,f,_,l⟩ := a
  obtain ⟨B,_,v,R,_,r,onto,s⟩ := b
  have inc : A ⊆ B := by
    intro y m
    rcases u.1 _ m with q|⟨z,k,rfl⟩
    · obtain ⟨i,ix,w,wn,rfl⟩ := mem_prod.mp q
      exact v.2.1 _ ix _ wn
    exact v.2.2 _ (sub k)
  have og := ot.sub gt
  have oh := ot.sub ht
  have step (i) (ig : i ∈ g) (a) (p : pair i a ∈ F) (j) (jh : j ∈ h) (q : pair j a ∈ R) :
      i ⊆ j := by
    induction i using ZFSet.inductionOn generalizing a j with
    | _ i ih =>
      intro z zi
      have zg := og.1 _ ig _ zi
      obtain ⟨c,cf,_⟩ := f.1.2 _ zg
      have ca := (pair_mem_prod.mp (f.1.1 cf)).2
      have aa := (pair_mem_prod.mp (f.1.1 p)).2
      obtain ⟨d,dh,dc⟩ := onto _ (inc ca)
      have dj := (s _ dh _ jh _ (inc ca) _ (inc aa) dc q).mpr
        ((l _ zg _ ig _ ca _ aa cf p).mp zi)
      have zd := ih z zi zg c cf d dh dc
      by_cases e : z = d
      · exact e.symm ▸ dj
      exact oh.2.1 _ jh _ dj _ (ord_cut (og.sub zg) (oh.sub dh) zd e)
  intro i ig
  obtain ⟨a,p,_⟩ := f.1.2 _ ig
  obtain ⟨j,jh,q⟩ := onto _ (inc (pair_mem_prod.mp (f.1.1 p)).2)
  by_cases e : i = j
  · exact e.symm ▸ jh
  exact oh.1 _ jh _ (ord_cut (og.sub ig) (oh.sub jh) (step i ig a p j jh q) e)

def offsets (M n t x : ZFSet.{u}) := pairSep (AtOffset M n x) t n

theorem offsets_mem (W : Space M) (nm : n ∈ M) (tm : t ∈ M) (xm : x ∈ M) :
    offsets M n t x ∈ M := by
  have p := two nm xm
  exact relation W tm nm p _
    (((domainTest W (parameter p 0).up.up.up (parameter p 1).up.up.up Slot.new.up Slot.new).and
      ((Test.inj W Slot.new.up.up.up Slot.new.up Slot.new).and
        ((Test.every W Slot.new.up (Test.someIn W Slot.new.up.up.up.up
          (Test.edge W Slot.new Slot.new.up Slot.new.up.up))).and
          (incTest W Slot.new.up.up.up Slot.new.up Slot.new))).ex).ex)
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end

import IU1772TuplesWidth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def tripleTest {α : Type (u+1)} {ctx : Env N α} {d l m s : α → ZFSet.{u}}
    (W : Space N) (hx : Slot ctx d) (hy : Slot ctx l) (hz : Slot ctx m) (hf : Slot ctx s) :
    Test ctx (fun v => pair (pair (d v) (l v)) (m v) ∈ s v) := by
  apply ((Test.pairIs W hx.up hy.up Slot.new).and (Test.edge W Slot.new hz.up hf.up)).ex.iff_of
  intro v hv
  exact ⟨fun ⟨b,_,e,k⟩ => by dsimp only at e k; subst b; exact k,
    fun k => ⟨_,W.pairing (hx.inside hv) (hy.inside hv),rfl,k⟩⟩

def copies (C t L : ZFSet.{u}) := pairSep
  (fun a b => Field a fun p x => Field b fun q y =>
    p = q ∧ x ≠ y ∧ (pair (pair x y) p ∈ L ∨ pair (pair y x) q ∈ L))
  (prod C t) (prod C t)

theorem copies_pair : pair (pair p x) (pair q y) ∈ copies C t L ↔
    (p ∈ C ∧ x ∈ t) ∧ (q ∈ C ∧ y ∈ t) ∧ p = q ∧ x ≠ y ∧
    (pair (pair x y) p ∈ L ∨ pair (pair y x) q ∈ L) := by
  simp only [copies,rel_pair,pair_mem_prod,field_pair]

theorem copies_mem (W : Space N) (cm : C ∈ N) (tm : t ∈ N) (lm : L ∈ N) :
    copies C t L ∈ N := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  let v := two lm tm
  let φ (p x q y : ZFSet.{u}) :=
    p = q ∧ x ≠ y ∧ (pair (pair x y) p ∈ L ∨ pair (pair y x) q ∈ L)
  exact relation W (W.prod cm tm) (W.prod cm tm) v _
    (fieldTest tr Slot.new.up (fun a p x => Field a.1 (φ p x))
      (fieldTest tr Slot.new.up.up (fun a => φ a.2.1 a.1)
        ((Test.eq Slot.new.up.up.up Slot.new.up).and ((Test.eq Slot.new.up.up Slot.new).not.and
          ((tripleTest W Slot.new.up.up Slot.new Slot.new.up.up.up (parameter v 0).up.up.up.up.up.up).or
            (tripleTest W Slot.new Slot.new.up.up Slot.new.up (parameter v 0).up.up.up.up.up.up))))))

theorem copies_simple : Simple (prod C t) (copies C t L) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro a ha
  obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod.mp ha
  refine ⟨fun k => (copies_pair.mp k).2.2.2.1 rfl,?_⟩
  intro b hb
  obtain ⟨q,hq,y,hy,rfl⟩ := mem_prod.mp hb
  rw [copies_pair,copies_pair]
  exact ⟨fun ⟨i,j,l,m,k⟩ => ⟨j,i,l.symm,Ne.symm m,k.symm⟩,
    fun ⟨i,j,l,m,k⟩ => ⟨j,i,l.symm,Ne.symm m,k.symm⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end

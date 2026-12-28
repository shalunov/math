import IU1772EastonProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem minimal {d : ZFSet.{u}} (o : OrdinalSet d) (t : j ∈ d) (e : ∃ f ∈ N, Cofinal j r f) :
    ∃ I ∈ d, Cof N r I := by
  obtain ⟨I,⟨a,p,v⟩,_⟩ := o.least (d := fun i => ∃ f ∈ N, Cofinal i r f) ⟨_,t,e⟩
  exact ⟨_,a,o.sub a,p,v⟩

theorem prior_bound (W : Space N) (rm : r ∈ N) (o : OrdinalSet r)
    (a : Cof N r I) (fm : f ∈ N) (fn : IsFunc I r f) (j₁ : j ∈ I) (im : I ∈ N) :
    ∃ z ∈ r, ∀ i ∈ j, ∀ x, pair i x ∈ f → x ∈ z := by
  let t := part j r f
  have tm : t ∈ N := inter_mem W fm (W.prod (W.down im j₁) rm)
  have q : IsFunc j r t := by
    refine ⟨fun _ m => (mem_inter.mp m).2,?_⟩
    intro i k
    obtain ⟨x,u,v⟩ := fn.2 _ (a.1.1 _ j₁ _ k)
    exact ⟨x,part_pair.mpr ⟨u,k,(pair_mem_prod.mp (fn.1 u)).2⟩,fun _ w => v _ (part_pair.mp w).1⟩
  by_contra! bad
  apply a.2.2 _ j₁
  refine ⟨_,tm,q,?_⟩
  intro z l
  obtain ⟨i,k,x,m,h⟩ := bad z l
  have xr := (pair_mem_prod.mp (fn.1 m)).2
  exact ⟨_,k,_,xr,part_pair.mpr ⟨m,k,xr⟩,(o.2.2 z l x xr).elim Or.inr
    (fun v => .inl (v.resolve_right h))⟩

def CeilingAt (I r f g x z : ZFSet.{u}) :=
  ∀ j ∈ I, pair x j ∈ g → ∀ i ∈ I, (i = j ∨ i ∈ j) → ∀ y ∈ r, pair i y ∈ f → y = z ∨ y ∈ z

section
variable {B : Type (u+1)} {ctx : Env N B} {a b c d e l : B → ZFSet.{u}}
variable (W : Space N)
include W in
def capTest (hi : Slot ctx a) (hr : Slot ctx b) (hf : Slot ctx c) (hg : Slot ctx d)
    (hx : Slot ctx e) (hz : Slot ctx l) :
    Test ctx (fun w => CeilingAt (a w) (b w) (c w) (d w) (e w) (l w)) :=
  Test.every W hi ((Test.edge W hx.up Slot.new hg.up).imp (Test.every W hi.up
    (((Test.eq Slot.new Slot.new.up).or (Test.mem Slot.new Slot.new.up)).imp
      (Test.every W hr.up.up ((Test.edge W Slot.new.up Slot.new hf.up.up.up).imp
        ((Test.eq Slot.new hz.up.up.up).or (Test.mem Slot.new hz.up.up.up)))))))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end

import IU1772ElementarySite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Past (U i f x : ZFSet.{u}) := ∃ j ∈ i, ∃ y ∈ U, pair j y ∈ f ∧ x ∈ y
def past (U i f : ZFSet.{u}) := ZFSet.sep (Past U i f) U

section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d : α → ZFSet.{u}} (W : Space N)
include W
def pastTest (hu : Slot ctx a) (hi : Slot ctx b) (hf : Slot ctx c) (hx : Slot ctx d) :
    Test ctx (fun v => Past (a v) (b v) (c v) (d v)) :=
  Test.someIn W hi (Test.someIn W hu.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).and (Test.mem hx.up.up Slot.new)))
end

theorem past_mem (W : Space N) (um : U ∈ N) (im : i ∈ N) (fm : f ∈ N) :
    past U i f ∈ N :=
  let v := (two im fm).cons um
  sep_mem W um v _ (pastTest W (parameter v 0) (parameter v 1) (parameter v 2) input)

theorem small_injection (W : Space N) (h : Arithmetic N n t) (a : Stable N χ) (tc : t ∈ χ)
    (ym : y ∈ N) (yu : y ⊆ sectionH N χ)
    (gm : g ∈ N) (inj : Injects y n g) : g ∈ sectionH N χ := by
  have nc := a.1.1.1.1 _ tc _ h.nt
  have b : Below N y n := ⟨g,gm,inj⟩
  have ix := indexed_below W h.idx ym b
  have l := compose_injections W gm ym h.idx.1 (graph_size W ix gm inj.1) b
  refine a.2.2.2.1 _ gm ?_ ⟨n,nc,h.reg.1.1,l⟩
  intro z m
  obtain ⟨x,p,j,q,rfl⟩ := mem_prod.mp (inj.1.1 m)
  exact a.2.2.2.2.1 _ (yu p) _ (a.2.2.1 (a.1.1.1.1 _ nc _ q))

theorem local_choices (W : Space N) (h : Arithmetic N n t) (a : Stable N χ) (tc : t ∈ χ)
    (idx : Indexed N (sectionH N χ)) (it : i ∈ t) (fm : f ∈ N)
    (fn : IsFunc i (sectionH N χ) f) (sm : ∀ j ∈ i, ∀ y, pair j y ∈ f → Below N y n) :
    ∃ F ∈ N, Single F ∧
      ∀ j ∈ i, ∀ y, pair j y ∈ f → ∃ g ∈ sectionH N χ, pair j g ∈ F ∧ Injects y n g := by
  let U := sectionH N χ
  have im := W.down h.tm it
  let R := pairSep (fun j g => ∃ y ∈ U, pair j y ∈ f ∧ Injects y n g) i U
  have v := (two fm h.idx.1).cons idx.1
  have rm : R ∈ N := relation W im idx.1 v _ (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (Test.inj W Slot.new (parameter v 2).up.up.up Slot.new.up)))
  obtain ⟨F,m,o,s,r⟩ := choose_relation W im idx rm
  refine ⟨F,m,o,?_⟩
  intro j ji y l
  have yu := (pair_mem_prod.mp (fn.1 l)).2
  obtain ⟨g,gm,inj⟩ := sm j ji y l
  have gu := small_injection W h a tc (W.down idx.1 yu) (a.2.1 _ yu) gm inj
  obtain ⟨k,b,q⟩ := r j ji g gu (rel_pair.mpr ⟨ji,gu,y,yu,l,inj⟩)
  obtain ⟨_,_,x,_,z,p⟩ := rel_pair.mp (s _ _ q)
  exact ⟨k,b,q,(fn.2 j ji).unique z l ▸ p⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end

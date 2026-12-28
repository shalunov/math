import IU1772AlgebraRules
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem expand_mono (sub : X ⊆ Y) (h : Expand n U R F K X i x) :
    Expand n U R F K Y i x := by
  rcases h with l|⟨r,m,j,q,k,p,e,y,u,z,v,a,b,c⟩
  · exact .inl l
  exact .inr ⟨r,m,j,q,k,p,e,y,u,z,v,sub a,sub b,c⟩

theorem least_graph (W : Space N) (nm : n ∈ N) (um : U ∈ N)
    (rm : R ∈ N) (fm : F ∈ N) (km : K ∈ N) :
    ∃ Z ∈ N, Z ⊆ prod n U ∧ Progress n U R F K Z ∧
      (∀ Y ∈ N, Y ⊆ prod n U → Progress n U R F K Y → Z ⊆ Y) ∧
      ∀ i x, pair i x ∈ Z → Expand n U R F K Z i x := by
  obtain ⟨V,p⟩ := W.power (W.prod nm um)
  let Z := pairSep (fun i x => ∀ Y ∈ V, Progress n U R F K Y → pair i x ∈ Y) n U
  have v := ((((two km p.1).cons fm).cons rm).cons um).cons nm
  have zm : Z ∈ N := relation W nm um v _
    (Test.every W (parameter v 5).up.up
      ((progressTest W (parameter v 0).up.up.up (parameter v 1).up.up.up (parameter v 2).up.up.up
        (parameter v 3).up.up.up (parameter v 4).up.up.up Slot.new).imp
        (Test.edge W Slot.new.up.up Slot.new.up Slot.new)))
  have least (Y) (l : Y ∈ V) (u : Progress n U R F K Y) : Z ⊆ Y := by
    intro w k
    obtain ⟨i,_,x,_,rfl,q⟩ := mem_pairSep.mp k
    exact q _ l u
  have act : Progress n U R F K Z := fun i h x k q =>
    rel_pair.mpr ⟨h,k,fun _ m u => u i h x k (expand_mono (least _ m u) q)⟩
  refine ⟨Z,zm,fun _ h => rel_sub h,act,fun Y m l => least Y ((p.2 Y).mpr ⟨m,l⟩),?_⟩
  let Y := pairSep (Expand n U R F K Z) n U
  have w := ((((two km zm).cons fm).cons rm).cons um).cons nm
  have ym : Y ∈ N := relation W nm um w _
    (expandTest W (parameter w 0).up.up (parameter w 1).up.up (parameter w 2).up.up
      (parameter w 3).up.up (parameter w 4).up.up (parameter w 5).up.up Slot.new.up Slot.new)
  have sub : Y ⊆ Z := by
    intro a h
    obtain ⟨i,k,x,l,rfl,u⟩ := mem_pairSep.mp h
    exact act i k x l u
  have b : Progress n U R F K Y := fun _ l _ k u => rel_pair.mpr ⟨l,k,expand_mono sub u⟩
  have g := least Y ((p.2 _).mpr ⟨ym,fun _ l => rel_sub l⟩) b
  exact fun _ _ h => (rel_pair.mp (g h)).2.2

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end

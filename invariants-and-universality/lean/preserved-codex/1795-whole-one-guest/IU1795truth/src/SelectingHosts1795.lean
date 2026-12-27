import HostCodes1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

def duo {A : Type*} (x y : A) : Assign A := fun i => if i = 0 then x else y

def tagging (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Binary B where
  value x y := (Fml.tag (.slot 0) (.slot 1) (.initial κ)).val 2 (duo x y)
  test s x y := Here.tag s x y (segment _ κ)
  valid x y := by
    filter_upwards [(Fml.tag (.slot 0) (.slot 1) (.initial κ)).sound 2 (duo x y)]
      with M w s a b r t
    have matchXY : Match s (duo x y) (duo a b) := by
      intro i
      unfold duo
      split
      · exact r
      exact t
    have l : Read s 2 (duo a b) (.slot 0) a := fun _ h => h 0 (by decide)
    have u : Read s 2 (duo a b) (.slot 1) b := fun _ h => h 1 (by decide)
    exact (w s _ matchXY).trans (Runs.tag l u (Read.initial κ))

theorem hasTag (c : Frame s.V s.m) (t : Here.hosts s T K) (z) (hz : z ∈ T) :
    ∃ y ∈ s.V, Here.tag s z y K := by
  obtain ⟨X,hX,e,he,m,hm,r,hr,o,ho,plain,group,weight,alt⟩ := t _ hz
  have md : ∃ a ∈ s.V, Here.optionHost s X e m r o a := by
    rcases alt with ⟨_,hD,_,hZ,w⟩|v
    · exact ⟨_,c.pair hD hZ,.inl ⟨_,hD,_,hZ,.refl _,w⟩⟩
    exact ⟨_,hX,.inr ⟨.refl _,v⟩⟩
  obtain ⟨_,ha,v⟩ := md
  exact ⟨_,c.pair (c.pair hX he) (c.pair (c.pair hm hr) (c.pair ho ha)),
    _,hX,_,he,_,hm,_,hr,_,ho,_,ha,plain,⟨.refl _,group,v⟩,weight⟩

/-- The image of a total internal graph stays below the original strict
bound. This also handles the empty list without choosing a default host. -/
theorem shortImage (c : Frame s.V s.m) {J Y : S.{u}}
    (hj : J ∈ s.V) (ht : T ∈ s.V) (hy : Y ∈ s.V) (hf : f ∈ s.V)
    (fn : SetFunction T Y f) (q : shorter s.V T J) :
    ∃ U ∈ s.V, shorter s.V U J ∧ ∀ y,
      y ∈ U ↔ y ∈ Y ∧ ∃ x ∈ T, pairSet x y ∈ f := by
  obtain ⟨u,hu,p⟩ := separate c hy (fun y => ∃ x ∈ T, pairSet x y ∈ f)
    ((con c ht).some ((con c hf).edge (var c) (var c).wk))
  obtain ⟨I,hI,E,hE,det,onto⟩ := q
  have rel : Relation c (alongList T E f) := fun i y =>
    (con c ht).some (((con c hE).edge i.wk (var c)).and ((con c hf).edge (var c) y.wk))
  obtain ⟨g,hg,w⟩ := rel.collect (c.down hj hI) hu
  refine ⟨_,hu,⟨_,hI,_,hg,?_,?_⟩,p⟩
  · intro i hi a ha b hb t l
    obtain ⟨_,x,j,r⟩ := (w.2 _ hi _ ha).mp t
    obtain ⟨_,y,k,q⟩ := (w.2 _ hi _ hb).mp l
    exact unique fn ((PSet.Mem.congr_left (pairSet_congr (det _ hi _ x _ y j k) (.refl a))).mp r) q
  intro y h
  obtain ⟨_,_,x,t⟩ := (p _).mp h
  obtain ⟨_,i,r⟩ := onto _ x
  exact ⟨_,i,(w.2 _ i _ h).mpr ⟨_,x,r,t⟩⟩

end IU1795.Forcing
end

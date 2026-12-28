import IU1772StationsConstruction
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

theorem successor_read (W : Space N) (um : U ∈ N) (ot : OrdinalSet t)
    (p : Governed t U F (Station N n t U R X T j)) :
    Successors N t F ∧ Hulls.History t U F := by
  have read (i) (_hi : i ∈ t) (s) (st : s ∈ t) (e : Step i s) (y) (sy : pair s y ∈ F) :
      part s U F ∈ y ∧ s ⊆ y ∧ Remembers U t s (part s U F) y := by
    rcases (p.2 _ st _ sy).2.2.2.1.2 with l|l
    · exact (nonlimit e l.1).elim
    exact l.2
  constructor
  · intro g gt s st e
    obtain ⟨y,sy,_⟩ := p.1.2 s st
    obtain ⟨_,b,q⟩ := read g gt s st e y sy
    obtain ⟨z,zt,h,_⟩ := (p.2 _ st _ sy).2.2.2.2
    refine ⟨y,W.down um (pair_mem_prod.mp (p.1.1 sy)).2,sy,b e.1,z,zt,h,?_⟩
    rintro i ig r rt ir w wt ⟨v,_,rv,u⟩
    have rs : r ∈ s := by
      rcases ot.2.2 _ rt _ gt with l|l|l
      · exact ot.2.1 _ st _ e.1 _ l
      · exact l.symm ▸ e.1
      rcases ir.2.2 _ l with k|k
      · exact (mem_asymm ig k).elim
      subst i
      exact (mem_asymm ig ig).elim
    have vu := (pair_mem_prod.mp (p.1.1 rv)).2
    exact q r rs v vu (part_pair.mpr ⟨rv,rs,vu⟩) w wt u
  refine ⟨fun _ l => (p.1.2 _ l).exists,fun _ l _ k => (p.2 _ l _ k).1,?_⟩
  intro i it s st e y sy
  exact ⟨_,(read i it s st e y sy).1,fun _ k _ q =>
    part_pair.mpr ⟨q,k,(pair_mem_prod.mp (p.1.1 q)).2⟩⟩

def Increasing (F : ZFSet.{u}) :=
  ∀ i x j y, pair i x ∈ F → pair j y ∈ F → i ∈ j → x ⊆ y

def Continuous (t F : ZFSet.{u}) :=
  ∀ i ∈ t, LimitIndex i → ∀ y, pair i y ∈ F →
    ∀ x, x ∈ y ↔ ∃ k ∈ i, ∃ z, pair k z ∈ F ∧ x ∈ z

theorem continuous_read (p : Governed t U F (Station N n t U R X T j)) : Continuous t F := by
  intro i it lim y iy x
  rcases (p.2 _ it _ iy).2.2.2.1.2 with h|h
  · refine ⟨?_,?_⟩
    · intro m
      obtain ⟨k,l,z,_,q,r⟩ := h.2 _ m
      exact ⟨k,l,z,(part_pair.mp q).1,r⟩
    rintro ⟨k,l,z,q,r⟩
    exact growth p q iy l r
  exact (h.1 lim).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end

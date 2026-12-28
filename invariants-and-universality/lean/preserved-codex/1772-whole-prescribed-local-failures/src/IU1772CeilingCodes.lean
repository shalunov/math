import IU1772CeilingFormula
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def valid (N χ Y : ZFSet.{u}) :=
  ZFSet.sep (fun z => ∃ x ∈ N, Point N χ z x) (prod χ Y)

theorem valid_mem (W : Space N) (cm : χ ∈ N) (ym : Y ∈ N) : valid N χ Y ∈ N := by
  have v := two cm ym
  exact sep_mem W (W.prod cm ym) v _ (pointTest W (parameter v 0).up input.up Slot.new).ex

theorem represent (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) (m : x ∈ sectionH N χ) :
    ∃ z ∈ valid N χ Y, Point N χ z x := by
  obtain ⟨U,u,t,xu,b,bc,_,f,fm,j⟩ := (section_iff W).mp m
  obtain ⟨i,xi,_⟩ := j.1.2 _ xu
  have ic := oc.1 _ bc _ (pair_mem_prod.mp (j.1.1 xi)).2
  let r := pairSep (Link U f) χ χ
  have v := two u fm
  have rm : r ∈ N := relation W cm cm v _
    (linkTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new)
  have h : Presents χ U f r := fun _ a _ k =>
    ⟨fun p => (rel_pair.mp p).2.2,fun p => rel_pair.mpr ⟨a,k,p⟩⟩
  have l : Point N χ (pair i r) x :=
    ⟨i,W.down cm ic,r,rm,rfl,U,u,b,bc,f,fm,t,xu,j,xi,h⟩
  have ry : r ∈ Y := (q.2 _).mpr ⟨rm,fun _ k => rel_sub k⟩
  exact ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ic,ry⟩,x,W.down u xu,l⟩,l⟩

theorem values (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) :
    x ∈ sectionH N χ ↔ ∃ z ∈ valid N χ Y, Point N χ z x :=
  ⟨represent W cm oc q,fun ⟨_,_,p⟩ => point_small W oc p⟩

theorem total_codes (oc : OrdinalSet χ) (m : z ∈ valid N χ Y) :
    ∃ x ∈ N, Point N χ z x ∧ ∀ y ∈ N, Point N χ z y → y = x := by
  obtain ⟨x,xm,p⟩ := (mem_sep.mp m).2
  exact ⟨x,xm,p,fun _ _ h => point_single oc h p⟩

def Bound (N χ Y : ZFSet.{u}) :=
  ∃ V ∈ N, ∀ z ∈ valid N χ Y, ∃ x ∈ V, Point N χ z x

theorem bound_iff (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) : Bound N χ Y ↔ sectionH N χ ∈ N := by
  constructor
  · rintro ⟨V,vm,b⟩
    let C := valid N χ Y
    have p := two cm (valid_mem W cm q.1)
    have eq : sectionH N χ = ZFSet.sep (fun x => ∃ z ∈ C, Point N χ z x) V := by
      apply ZFSet.ext
      intro x
      rw [values W cm oc q,mem_sep]
      refine ⟨fun k => ⟨?_,k⟩,fun k => k.2⟩
      obtain ⟨z,zc,u⟩ := k
      obtain ⟨y,yv,l⟩ := b _ zc
      exact point_single oc l u ▸ yv
    rw [eq]
    exact sep_mem W vm p _ (Test.someIn W (parameter p 1)
      (pointTest W (parameter p 0).up Slot.new input.up))
  intro m
  refine ⟨_,m,?_⟩
  intro z h
  obtain ⟨x,_,p⟩ := (mem_sep.mp h).2
  exact ⟨x,point_small W oc p,p⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end

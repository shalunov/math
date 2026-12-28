import IU1772SingularsLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem chart_cover (W : Space N) (it : Indexed N t) (ijs : Indexed N (prod I s))
    (fm : f ∈ N) (cf : Cofinal I t f)
    (xm : X ∈ N) (gm : F ∈ N) (k : IsFunc t X F)
    (c : ∀ z ∈ t, ∀ g, pair z g ∈ F → Injects (insert z z) s g) :
    Below N t (prod I s) := by
  let R := pairSep (fun x p => split N p fun i y =>
    ∃ z ∈ t, pair i z ∈ f ∧ ∃ g ∈ X, pair z g ∈ F ∧ pair x y ∈ g) t (prod I s)
  have v := ((two it.1 xm).cons gm).cons fm
  have rm : R ∈ N := relation W it.1 ijs.1 v _
    (splitTest W Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i y =>
      ∃ z ∈ t, pair i z ∈ f ∧ ∃ g ∈ X, pair z g ∈ F ∧ pair w.2.1 y ∈ g)
      (Test.someIn W (parameter v 2).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up.up.up).and
          (Test.someIn W (parameter v 3).up.up.up.up.up
            ((Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up.up.up).and
              (Test.edge W Slot.new.up.up.up.up.up Slot.new.up.up Slot.new))))))
  refine thin_relation W it.1 ijs rm ?_ ?_
  · intro x xt
    obtain ⟨i,l,z,h,a,u⟩ := cf.2 _ xt
    obtain ⟨g,b,_⟩ := k.2 _ h
    have gx := (pair_mem_prod.mp (k.1 b)).2
    obtain ⟨y,p,_⟩ := (c _ h _ b).1.2 _ (mem_insert_iff.mpr u)
    have ys := (pair_mem_prod.mp ((c _ h _ b).1.1 p)).2
    have m := pair_mem_prod.mpr ⟨l,ys⟩
    have w := W.down ijs.1 m
    have im : i ∈ N := W.down (W.down w (mem_insert _ _)) (mem_singleton.mpr rfl)
    have ym : y ∈ N := W.down (W.down w (show ({i,y} : ZFSet.{u}) ∈ pair i y from
      mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)))) (mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)))
    exact ⟨_,m,rel_pair.mpr ⟨xt,m,split_iff.mpr ⟨im,ym,z,h,a,g,gx,b,p⟩⟩⟩
  intro x y p a b
  obtain ⟨_,m,v₁⟩ := rel_pair.mp a
  obtain ⟨i,_,u,_,rfl⟩ := mem_prod.mp m
  obtain ⟨_,_,z,h,w,g,_,d,r⟩ := split_iff.mp v₁
  obtain ⟨_,_,z',_,w',g',_,d',r'⟩ := split_iff.mp (rel_pair.mp b).2.2
  have eq := single_value cf.1 w' w
  subst z'
  have e₁ := single_value k d' d
  subst g'
  exact (c _ h _ d).2 _ _ _ r r'
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end

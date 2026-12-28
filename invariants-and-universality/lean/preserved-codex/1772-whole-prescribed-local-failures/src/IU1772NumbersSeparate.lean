import IU1772NumbersCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem make_code (V : Space N) (nm : n ∈ N) (tm : t ∈ N) (xm : X ∈ N)
    (fm : f ∈ N) (inj : Injects t X f) (pc : Pow N (prod n n) Y)
    (b : Below N n (payload t R j)) : ∃ y ∈ Y, RowCode N n t R X f j y := by
  obtain ⟨g,m,a⟩ := b
  have s : Injects n t g := by
    refine ⟨⟨?_,a.1.2⟩,a.2⟩
    intro w l
    obtain ⟨i,k,z,u,rfl⟩ := mem_prod.mp (a.1.1 l)
    exact pair_mem_prod.mpr ⟨k,(payload_iff.mp u).1⟩
  let y := pairSep (fun i k => ∃ z ∈ t, pair i z ∈ g ∧ ∃ u ∈ X, pair z u ∈ f ∧ k ∈ u) n n
  have v := ((two tm xm).cons m).cons fm
  have ym : y ∈ N := relation V nm nm v _
    (Test.someIn V (parameter v 2).up.up
      ((Test.edge V Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        (Test.someIn V (parameter v 3).up.up.up
          ((Test.edge V Slot.new.up Slot.new (parameter v 0).up.up.up.up).and
            (Test.mem Slot.new.up.up Slot.new)))))
  refine ⟨_,(pc.2 _).mpr ⟨ym,rel_sub⟩,_,m,s,?_⟩
  intro i l z h p
  refine ⟨(payload_iff.mp (pair_mem_prod.mp (a.1.1 p)).2).2,?_⟩
  intro u k q w r
  refine ⟨?_,fun a => rel_pair.mpr ⟨l,r,z,h,p,u,k,q,a⟩⟩
  intro e₁
  obtain ⟨_,_,z',_,p',u',_,q',c⟩ := rel_pair.mp e₁
  have eq := single_value s.1 p' p
  subst z'
  exact single_value inj.1 q' q ▸ c

theorem code_unique (W : Space N) (nm : n ∈ N) (rn : Initial N n)
    (sub : M ⊆ N) (locked : LockedIntersections M n t e R)
    (pc : Pow M n X) (inj : Injects t X f) (je : j ∈ e) (ke : k ∈ e)
    (c : RowCode N n t R X f j y) (d : RowCode N n t R X f k y) : j = k := by
  by_contra ne
  obtain ⟨A,am,⟨s,sn,_,b⟩,q⟩ := locked j je k ke ne
  obtain ⟨g,m,v,l⟩ := c
  obtain ⟨h,_,u,r⟩ := d
  have a : Below N n A := by
    refine ⟨g,m,⟨?_,v.1.2⟩,v.2⟩
    intro p z
    obtain ⟨i,w,x,hx,rfl⟩ := mem_prod.mp (v.1.1 z)
    obtain ⟨x',p',_⟩ := u.1.2 i w
    have h' := (pair_mem_prod.mp (u.1.1 p')).2
    obtain ⟨a,z₁,_⟩ := inj.1.2 x hx
    obtain ⟨b,z₂,_⟩ := inj.1.2 x' h'
    have ax := (pair_mem_prod.mp (inj.1.1 z₁)).2
    have bx := (pair_mem_prod.mp (inj.1.1 z₂)).2
    obtain ⟨jx,one⟩ := l _ w _ hx z
    obtain ⟨kx,two⟩ := r _ w _ h' p'
    have eq : a = b := by
      ext c
      by_cases cn : c ∈ n
      · exact (one _ ax z₁ _ cn).symm.trans (two _ bx z₂ _ cn)
      exact iff_of_false (fun m => cn (((pc.2 _).mp ax).2 m))
        (fun m => cn (((pc.2 _).mp bx).2 m))
    have xx := inj.2 _ _ _ z₁ (eq.symm ▸ z₂)
    refine pair_mem_prod.mpr ⟨w,?_⟩
    rw [← q]
    exact mem_inter.mpr ⟨payload_iff.mpr ⟨hx,jx⟩,payload_iff.mpr ⟨hx,xx.symm ▸ kx⟩⟩
  exact rn.2 _ sn (compose_injections W nm (sub am) (W.down nm sn) a (lift_injection sub b))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end

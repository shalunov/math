import IU1772StationsPast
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

theorem past_size (W : Space N) (h : Arithmetic N n t) (a : Stable N χ) (tc : t ∈ χ)
    (idx : Indexed N (sectionH N χ)) (it : i ∈ t) (fm : f ∈ N)
    (fn : IsFunc i (sectionH N χ) f) (sm : ∀ j ∈ i, ∀ y, pair j y ∈ f → Below N y n) :
    Below N (past (sectionH N χ) i f) n := by
  let U := sectionH N χ
  let Y := past U i f
  have im := W.down h.tm it
  have m : Y ∈ N := past_mem W idx.1 im fm
  have nm := h.idx.1
  have p := W.prod im nm
  have b := compose_injections W p (W.prod nm nm) nm
    (times W im nm nm nm (h.bound i it) (identity_below W nm (fun _ k => k))) h.sq
  obtain ⟨F,u,o,l⟩ := local_choices W h a tc idx it fm fn sm
  let R := pairSep (fun x z => split N z fun j k => ∃ g ∈ U,
    pair j g ∈ F ∧ pair x k ∈ g) Y (prod i n)
  have v := two u idx.1
  have rm : R ∈ N := relation W m p v _
    (splitTest W Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) j k => ∃ g ∈ U, pair j g ∈ F ∧ pair w.2.1 k ∈ g)
      (Test.someIn W (parameter v 1).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up.up.up).and
          (Test.edge W Slot.new.up.up.up.up Slot.new.up Slot.new))))
  refine compose_injections W m p nm (thin_relation W m (indexed_below W h.idx p b) rm ?_ ?_) b
  · intro x xy
    obtain ⟨_,j,ji,y,_,jy,k⟩ := mem_sep.mp xy
    obtain ⟨g,gu,jg,d⟩ := l j ji y jy
    obtain ⟨s,xs,_⟩ := d.1.2 x k
    have sn := (pair_mem_prod.mp (d.1.1 xs)).2
    have z := pair_mem_prod.mpr ⟨ji,sn⟩
    exact ⟨_,z,rel_pair.mpr ⟨xy,z,split_iff.mpr ⟨W.down im ji,W.down nm sn,g,gu,jg,xs⟩⟩⟩
  intro x y z p q
  obtain ⟨j,ji,k,_,rfl⟩ := mem_prod.mp (rel_pair.mp p).2.1
  obtain ⟨v,_,jv,xk⟩ := (split_iff.mp (rel_pair.mp p).2.2).2.2
  obtain ⟨w,_,jw,yk⟩ := (split_iff.mp (rel_pair.mp q).2.2).2.2
  obtain ⟨u,ju,_⟩ := fn.2 j ji
  obtain ⟨g,_,jg,d⟩ := l _ ji _ ju
  exact d.2 _ _ _ (o _ _ _ jv jg ▸ xk) (o _ _ _ jw jg ▸ yk)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end

import IU11121RowsRankFlag
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem full_continuum (law : Law V i b μ p d ρ)
    (ma : V.mem a b) (full : V.app μ a = V.app μ i) : V.AtMost (V.power V.omega) a := by
  have m := law.1.2.1
  have big : ¬ V.AtMost a V.omega := by
    intro sm
    have zero := (countable_null law.1.1 m (law_atomless law)
      (field_sub (sigma_field m.1) ma) sm).2
    exact probability_full m (full.symm.trans zero)
  obtain ⟨k,inf,ak,ka⟩ := large_card big
  obtain ⟨_,_,_,_,_,x,_,_,_,_,_,P,rank,_,_,ds,_⟩ := law.2.2.2.2
  obtain ⟨s,ms,pre,eq⟩ := ds.2 a ma
  obtain ⟨T,box⟩ := V.cartesian a V.two
  have st := rank_with_flag P rank (P.sub ms) (fun _ h => ((pre _).mp h).2) box
  have two : V.sub V.two V.omega := V.omega_ord.1 _
    (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  have sk := ZFCModel.trans st (prod_size inf box ak
    (ZFCModel.trans (sub_bound two) (small_omega inf)))
  obtain ⟨S,sq⟩ := V.cartesian s s
  have fg := eq.symm.trans (full.trans (same_unit m.2.2.2.2.1 P.probability.2.2.2.2.1))
  exact ZFCModel.trans (square_full P ms fg sq) (ZFCModel.trans (prod_size inf sq sk sk) ka)

theorem positive_continuum (law : Law V i b μ p d ρ)
    (ma : V.mem a b) (pos : V.app μ a ≠ V.empty) : V.AtMost (V.power V.omega) a := by
  have pr := law.1.2.1
  have al := sigma_field pr.1
  obtain ⟨ν,cond⟩ := condition_probability pr ma pos
  have na := conditioned_atomless law.1.1 pr (law_atomless law) cond
  have fa : V.app ν a = V.app ν i := by
    apply (complement_zero_iff cond.1 ma).mp
    have dis : Intersection V.toSets (omitE V i a) a V.empty := fun z =>
      iff_of_false (V.laws.empty_spec z) (fun h => ((onO _ _ _ _).mp h.1).2 h.2)
    exact (cond.2 _ _ (inO al al.2.1 ma) dis).2.mpr pr.2.2.2.1
  obtain ⟨g,tr,inj⟩ := diffuse_injection law.1 cond.1 na
  obtain ⟨s,ms,pre,eq⟩ := tr.2 a ma
  have full := eq.trans (fa.trans (same_unit cond.1.2.2.2.2.1 pr.2.2.2.2.1))
  exact ZFCModel.trans (full_continuum law ms full)
    (image_bound tr.1.1 inj (fun _ m => ((pre _).mp m).1) (fun _ m => ((pre _).mp m).2))

end
end IU11121.Spectra.FreshRows

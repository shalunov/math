import IU1772StationsEnlarge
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

theorem station_step (W : Space N) (h : Arithmetic N n t) (a : Stable N χ) (tc : t ∈ χ)
    (idx : Indexed N (sectionH N χ)) (d : Adequate N n (sectionH N χ) R X)
    (rows : HitsClubs M N n t e T) (read : TrueTrims N n t e T) (je : j ∈ e)
    (it : i ∈ t) (fm : f ∈ N) (l : Governed i (sectionH N χ) f
      (Station N n t (sectionH N χ) R X T j)) :
    ∃ y ∈ sectionH N χ, Station N n t (sectionH N χ) R X T j i f y := by
  let U := sectionH N χ
  have oc := a.1.1.1
  have nc := oc.1 _ tc _ h.nt
  have tu : t ⊆ U := fun _ k => a.2.2.1 (oc.1 _ tc _ k)
  have yU {y} (k : Reach.Bunch N n U y) := Reach.bunch_in h.reg.1.1 nc a.2.2.2.1 k
  have b := past_size W h a tc idx it fm l.1 (fun _ k _ p => (l.2 _ k _ p).2.1)
  obtain ⟨z,zt,face⟩ := past_marker W h (W.down h.tm it) idx.1 fm b l
  by_cases lim : LimitIndex i
  · have m := past_mem W idx.1 (W.down h.tm it) fm
    exact ⟨_,yU ⟨m,fun _ k => (mem_sep.mp k).1,b⟩,limit_rule (h.rt.1.1.sub it) l b zt face lim⟩
  have fu := a.2.2.2.2.2 _ (oc.1 _ tc _ it) _ fm l.1
  obtain ⟨rm,ops,rb,xm,xu,xb,_⟩ := d
  obtain ⟨m,s,p⟩ := enlarge W h idx.1 tu ⟨xm,xu,xb⟩ it fu b zt
  obtain ⟨v,vt,q,_,_,Y,ym,yu,⟨g,w⟩,r,c⟩ := hit W h idx.1 tu rm ops rb m s p rows read je
  obtain ⟨k,follows⟩ := remembers h.rt.1.1 l zt face g
  exact ⟨Y,yU ⟨ym,yu,r⟩,yu,r,⟨k,w⟩,follows lim,v,vt,c,.inr q⟩

theorem build (W : Space N) (h : Arithmetic N n t) (a : Stable N χ) (tc : t ∈ χ)
    (idx : Indexed N (sectionH N χ)) (d : Adequate N n (sectionH N χ) R X)
    (rows : HitsClubs M N n t e T) (read : TrueTrims N n t e T) (je : j ∈ e)
    (tm : T ∈ N) (jm : j ∈ N) :
    ∃ F ∈ N, F ∈ sectionH N χ ∧ Governed t (sectionH N χ) F
      (Station N n t (sectionH N χ) R X T j) := by
  have k := station_defined W h.idx.1 h.tm idx.1 d.1 d.2.2.2.1 tm jm
  obtain ⟨F,m,r⟩ := recursive W h.tm h.rt.1.1 idx k
    (fun _ it _ fm l => station_step W h a tc idx d rows read je it fm l)
  exact ⟨F,m,a.2.2.2.2.2 t tc F m r.1,r⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end

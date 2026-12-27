import IU1772TagMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! The very same prefix filter also projects to a generic on the
first-graph order. Read the host there by literal incidence. -/

section
variable (W : Space M) (P Q : InternalForcing M)
def back (G : Set (together W P Q).Conditions) : Set Q.Conditions :=
  {q | ∃ p ∈ P.carrier, ∃ r ∈ G, r.val = pair p q.val}

theorem back_generic {G : Set (together W P Q).Conditions} (hG : Generic (together W P Q) G) :
    Generic Q (back W P Q G) := by
  constructor
  · obtain ⟨r,hr⟩ := hG.nonempty
    obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp r.property
    exact ⟨⟨_,hq⟩,p,hp,r,hr,e⟩
  · rintro x y ⟨p,hp,r,hr,er⟩ ⟨q,hq,s,hs,es⟩
    obtain ⟨v,hv,vr,vs⟩ := hG.directed hr hs
    obtain ⟨k,hk,l,hl,ev⟩ := mem_prod.mp v.property
    unfold InternalForcing.le at vr vs
    rw [ev,er] at vr
    rw [ev,es] at vs
    exact ⟨⟨_,hl⟩,⟨k,hk,v,hv,ev⟩,((together_le W P Q hk hl hp x.property).mp vr).2,
      ((together_le W P Q hk hl hq y.property).mp vs).2⟩
  · rintro x y ⟨p,hp,r,hr,e⟩ le
    let s : (together W P Q).Conditions := ⟨pair p y.val,pair_mem_prod.mpr ⟨hp,y.property⟩⟩
    refine ⟨_,hp,s,hG.upward hr ?_,rfl⟩
    unfold InternalForcing.le
    rw [e]
    exact (together_le W P Q hp x.property hp y.property).mpr ⟨P.refl ⟨p,hp⟩,le⟩
  · intro D hd sub dense
    have m := W.prod P.carrier_mem hd
    have l : prod P.carrier D ⊆ (together W P Q).carrier := by
      intro x hx
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp hx
      exact pair_mem_prod.mpr ⟨hp,sub hq⟩
    have step (r : (together W P Q).Conditions) :
        ∃ s, (together W P Q).le s r ∧ s.val ∈ prod P.carrier D := by
      obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp r.property
      obtain ⟨y,le,h⟩ := dense ⟨q,hq⟩
      refine ⟨⟨pair p y.val,pair_mem_prod.mpr ⟨hp,y.property⟩⟩,?_,pair_mem_prod.mpr ⟨hp,h⟩⟩
      unfold InternalForcing.le
      rw [e]
      exact (together_le W P Q hp y.property hp hq).mpr ⟨P.refl ⟨p,hp⟩,le⟩
    obtain ⟨r,hr,k⟩ := hG.meets m l step
    obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp k
    exact ⟨⟨q,sub hq⟩,⟨_,hp,r,hr,e⟩,hq⟩

theorem back_host {G : Set (together W P Q).Conditions} (hG : Generic (together W P Q) G)
    {Z : Code (together W P Q)} (h : ReadsTable (together W P Q)
      (host M t (together W P Q).carrier) Z) (ha : a ∈ prod t t) :
    a ∈ Z.get G ↔ ∃ q ∈ back W P Q G, split M q.val (fun _ g => a ∈ g) := by
  rw [h hG]
  constructor
  · rintro ⟨r,hr,k⟩
    obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp r.property
    have bit : HostBit M a r.val := (rel_pair.mp k).2.2
    rw [e] at bit
    exact ⟨⟨_,hq⟩,⟨p,hp,r,hr,e⟩,(split_iff.mp bit).2.2⟩
  · rintro ⟨q,⟨p,hp,r,hr,e⟩,k⟩
    refine ⟨r,hr,rel_pair.mpr ⟨ha,r.property,?_⟩⟩
    rw [e]
    exact split_iff.mpr ⟨W.down P.carrier_mem hp,W.down Q.carrier_mem q.property,k⟩
end

end MixedBV.Ground.Relative.Native.Signed
end

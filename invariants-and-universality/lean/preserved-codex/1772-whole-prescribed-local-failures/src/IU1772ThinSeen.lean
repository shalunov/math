import IU1772ThinPadding
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem early (W : Space M) (W' : Space N) (sub : M ⊆ N) (sh : NoShort M N t)
    (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (ht : Indexed M t) (nt : Next M n t) (he : Indexed M e) (xm : X ∈ M)
    {b : El t → ZFSet.{u}} (enc : Encoded N b) (bx : ∀ j, b j ∈ X)
    (bs : ∀ j, b j ⊆ e) (sm : ∀ j, SmallIn M n (b j))
    (rows : ∀ j : El t, payload e R j.val = b j) (kt : k ∈ t) :
    collect e k R ∈ M ∧ Below M (collect e k R) n := by
  have km := W.down ht.1 kt
  have ot := nt.2.1.1
  let V := fun j : El k => (⟨j.val,ot.1 _ kt _ j.property⟩ : El t)
  let v := fun j => b (V j)
  have en : Encoded N v := by
    obtain ⟨F,m,r⟩ := enc
    exact ⟨F,m,fun j => r (V j)⟩
  obtain ⟨g,m,f,all⟩ := encoded_fn W' (sub km) (sub xm) en (fun j => bx (V j))
  have em : Encoded M v := ⟨g,sh _ kt _ xm _ m f,fun j z =>
    ⟨fun l => (f.2 _ j.property).unique l (all j),fun eq => eq.symm ▸ all j⟩⟩
  obtain ⟨a,am,r⟩ := Encoded.merge W km he.1 em (fun j => bs (V j))
  have eq : collect e k R = a := by
    apply ZFSet.ext
    intro x
    rw [collect_iff,r]
    constructor
    · rintro ⟨xe,j,h,l⟩
      refine ⟨⟨j,h⟩,?_⟩
      change x ∈ b (V ⟨j,h⟩)
      rw [← rows]
      exact payload_iff.mpr ⟨xe,l⟩
    rintro ⟨j,l⟩
    change x ∈ b (V j) at l
    rw [← rows] at l
    exact ⟨(payload_iff.mp l).1,_,j.property,(payload_iff.mp l).2⟩
  rw [eq]
  refine ⟨am,to_previous W ht.1 nt am (Merged.small W km he
    (fun u m => successor_sum W H hn reg dn hi ht nt u m kt) em
    (fun j => bs (V j)) ?_ r)⟩
  intro j
  obtain ⟨d,l,o,p⟩ := sm (V j)
  exact ⟨d,ot.1 _ nt.1 _ l,o,p⟩

def profiles (M n A k : ZFSet.{u}) :=
  prod (Short M n A) (Short M n (prod A k))

theorem profiles_size (W : Space M) (H : Hyp M D L) (hn : Indexed M n)
    (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (ht : Indexed M t) (nt : Next M n t) (kt : k ∈ t) (am : A ∈ M) (b : Below M A n) :
    profiles M n A k ∈ M ∧ Below M (profiles M n A k) n := by
  have km := W.down ht.1 kt
  have m := W.prod am km
  have l := W.prod hn.1 hn.1
  have sq := square W H hn reg dn hi
  have j := compose_injections W m l hn.1
    (times W am hn.1 km hn.1 b (previous W ht.1 nt kt)) sq
  have u := short_mem W hn.1 am
  have v := short_mem W hn.1 m
  exact ⟨W.prod u v,compose_injections W (W.prod u v) l hn.1
    (times W u hn.1 v hn.1 (short_count W H hn reg dn hi am b)
      (short_count W H hn reg dn hi m j)) sq⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end

import IU1772ResolveBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem insert_lock (fresh : ∀ i, pair i z ∉ f) :
    Lock (insert j a) (insert (pair j z) f) a f := by
  refine ⟨fun _ k => mem_insert_of_mem _ k,fun _ k => mem_insert_of_mem _ k,?_⟩
  intro d _ l _ ne y
  refine ⟨?_,fun ⟨x,w⟩ => ⟨mem_insert_of_mem _ x,mem_insert_of_mem _ w⟩⟩
  rintro ⟨s,v⟩
  rcases mem_insert_iff.mp s with eq|s'
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases mem_insert_iff.mp v with e|v'
    · exact (ne (pair_inj.mp e).1.symm).elim
    exact (fresh _ v').elim
  rcases mem_insert_iff.mp v with eq|v'
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact (fresh _ s').elim
  exact ⟨s',v'⟩

theorem insert_tier (W : Space M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (hn : n ∈ M) (reg : Regular M n) (ht : t ∈ M) (he : e ∈ M)
    (u : Tier M e t n a f) (hj : j ∈ e) (hz : z ∈ t) (fresh : ∀ i, pair i z ∉ f) :
    Tier M e t n (insert j a) (insert (pair j z) f) := by
  have jm := W.down he hj
  have zm := W.down ht hz
  refine ⟨?_,?_,?_,?_⟩
  · intro l k
    exact (mem_insert_iff.mp k).elim (fun h => h.symm ▸ hj) fun l' => u.1 l'
  · intro w k
    rcases mem_insert_iff.mp k with rfl|l
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hz⟩
    obtain ⟨d,dk,y,yt,rfl⟩ := mem_prod.mp (u.2.1 l)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ dk,yt⟩
  · by_cases h : j ∈ a
    · have eq : insert j a = a := ZFSet.ext (fun x => mem_insert_iff.trans
        ⟨fun b => b.elim (fun p => p.symm ▸ h) id,Or.inr⟩)
      rw [eq]
      exact u.2.2.1
    exact room W hd dn hi hn reg u.2.2.1 jm h
  intro l le
  obtain ⟨pm,sm⟩ := u.2.2.2 l le
  by_cases eq : l = j
  · subst l
    have v : payload t (insert (pair j z) f) j = insert z (payload t f j) := by
      apply ZFSet.ext
      intro y
      rw [payload_iff,mem_insert_iff,mem_insert_iff,payload_iff,pair_inj]
      constructor
      · rintro ⟨k,⟨_,rfl⟩|h⟩
        · exact .inl rfl
        exact .inr ⟨k,h⟩
      rintro (rfl|⟨k,h⟩)
      · exact ⟨hz,.inl ⟨rfl,rfl⟩⟩
      exact ⟨k,.inr h⟩
    rw [v]
    exact ⟨insert_mem W zm pm,room W hd dn hi hn reg sm zm (fun k => fresh _ (payload_iff.mp k).2)⟩
  have v : payload t (insert (pair j z) f) l = payload t f l := by
    apply ZFSet.ext
    intro y
    rw [payload_iff,mem_insert_iff,pair_inj,payload_iff]
    simp only [eq,false_and,false_or]
  exact v.symm ▸ And.intro pm sm

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

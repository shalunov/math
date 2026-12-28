import IU1772ThinOptions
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


variable {G : Set P.Conditions}

theorem remains_regular (W : Space M) (W' : Space N) (ht : t ∈ M) (ht' : t ∈ N)
    (rt : Regular M t) (nt : n ∈ t) (dn : D ∈ n) (cc : BoundedChoices P t)
    (gen : Generic P G) (rd : Reads P G N (prod t t)) : Regular N t := by
  have o := rt.1.1
  have co : Cof N t t := by
    refine ⟨o,W'.diagonal ht',?_⟩
    rintro I it ⟨f,fm,fn,cf⟩
    obtain ⟨F,m,r⟩ := rd _ fm
    obtain ⟨k,kt,b⟩ := uniform W (high_index W ht rt nt dn) rt it
      (options_mem W P ht m) (options_bound W ht o cc m)
    obtain ⟨i,j,y,yt,e,v⟩ := cf _ kt
    have l := o.1 _ it _ j
    obtain ⟨x,xt,a,w⟩ := capture W ht o m gen l ⟨_,yt,(r _ (pair_mem_prod.mpr ⟨l,yt⟩)).mp e⟩
    have eq := (fn.2 _ j).unique ((r _ (pair_mem_prod.mpr ⟨l,xt⟩)).mpr w) e
    have yk : y ∈ k := eq ▸ b _ j _ xt a
    rcases v with rfl|u
    · exact mem_asymm yk yk
    exact mem_asymm yk u
  refine ⟨⟨o,?_⟩,co⟩
  rintro I k ⟨f,fm,x⟩
  exact co.2.2 _ k (inverse_cofinal W' ht' k fm x)

def OldClub (M N t : ZFSet.{u}) :=
  ∀ C ∈ N, Club t C → ∃ B ∈ M, Club t B ∧ B ⊆ C

theorem club_transfer (W : Space M) (W' : Space N) (ht : t ∈ M) (ht' : t ∈ N)
    (rt : Regular M t) (nt : n ∈ t) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (cc : BoundedChoices P t) (gen : Generic P G) (rd : Reads P G N (prod t t)) :
    OldClub M N t := by
  intro C cm cl
  let A := pairSep (fun i y => i ∈ y ∧ y ∈ C) t t
  have v := two cm ht'
  have am : A ∈ N := relation W' ht' ht' v _
    ((Test.mem Slot.new.up Slot.new).and (Test.mem Slot.new (parameter v 0).up.up))
  obtain ⟨F,m,r⟩ := rd _ am
  have rm := options_mem W P ht m
  have o := rt.1.1
  refine ⟨_,limits_mem W ht rm,closure_club W ht rt nt reg dn hi rm
    (options_bound W ht o cc m),?_⟩
  intro z l
  obtain ⟨zt,_,ne,k⟩ := mem_sep.mp l
  refine cl.2.2 _ zt ne ?_
  intro x xz
  have xt := o.1 _ zt _ xz
  obtain ⟨y,cy,xy⟩ := cl.2.1 _ xt
  have yt := cl.1 cy
  obtain ⟨w,wt,b,q⟩ := capture W ht o m gen xt
    ⟨_,yt,(r _ (pair_mem_prod.mpr ⟨xt,yt⟩)).mp (rel_pair.mpr ⟨xt,yt,xy,cy⟩)⟩
  obtain ⟨_,_,xw,cw⟩ := rel_pair.mp ((r _ (pair_mem_prod.mpr ⟨xt,wt⟩)).mpr q)
  exact ⟨_,k _ xz _ wt b,cw,xw⟩

theorem transfer_hits (old : OldClub M N t) {L : ZFSet.{u}}
    (seen : HitsClubs L M n t e R) : HitsClubs L N n t e R := by
  intro j hj C m k
  obtain ⟨B,bm,cl,sub⟩ := old C m k
  obtain ⟨z,l,w⟩ := seen j hj B bm cl
  exact ⟨_,sub l,w⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end

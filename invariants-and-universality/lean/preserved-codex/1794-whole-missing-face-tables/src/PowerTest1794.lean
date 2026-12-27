import OldCardinals1794

/-! A bounded predicate expresses that a smaller ordinal maps onto a given power set. The containing graph space is fixed independently of the argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A N : Obj.{u}}

def PowerTest (S N x y : Obj.{u}) :=
  ∃ F ∈ N, SingleOn y S F ∧
    ∀ z ∈ S, (∀ i ∈ z, i ∈ x) → ∃ j ∈ y, pairSet j z ∈ F

theorem Ground.power_test (d : Ground V) (hk : K ∈ V) (o : OrdinalDomain K)
    (hs : S ∈ V) (p : FullSubsets V K S) (pr : Cartesian K S T)
    (hv : N ∈ V) (v : FullSubsets V T N) (hx : x ∈ K) (hy : y ∈ K)
    (ha : A ∈ V) (u : FullSubsets V x A) : PowerTest S N x y ↔ SetAtMost V A y := by
  have sub (z) (hz : z ∈ A) : z ∈ S :=
    (p _ (d.trans ha hz)).mpr (PSet.subset_iff.mpr fun _ h =>
      o.trans hx (PSet.subset_iff.mp ((u _ (d.trans ha hz)).mp hz) h))
  constructor
  · rintro ⟨_,hf,m,r⟩
    exact ⟨_,d.trans hv hf,fun _ h _ h' _ h'' => m _ h _ (sub _ h') _ (sub _ h''),
      fun _ h => r _ (sub _ h) (fun _ l => PSet.subset_iff.mp ((u _ (d.trans ha h)).mp h) l)⟩
  · rintro ⟨F,hf,m,r⟩
    let f (i z : Obj.{u}) := pairSet i z ∈ F
    have fm : Binary V f := by unfold Binary f;ground_formula
    obtain ⟨G,hg,e,w⟩ := d.relation (d.trans hk hy) ha f fm
      (fun _ _ _ _ ei ez => (PSet.Mem.congr_left (pairSet_congr ei ez)).mp)
    have inc : G ⊆ T := by
      apply PSet.subset_iff.mpr
      intro z h
      obtain ⟨_,hi,_,hz,eq⟩ := e _ h
      exact (pr _).mpr ⟨_,o.trans hy hi,_,sub _ hz,eq⟩
    have ran (i z) (h : pairSet i z ∈ G) : z ∈ A := by
      obtain ⟨_,_,_,hz,eq⟩ := e _ h
      exact (PSet.Mem.congr_left (groundPair_inj eq).2).mpr hz
    refine ⟨_,(v _ hg).mpr inc,fun i hi _ _ _ _ h l => m _ hi _ (ran _ _ h) _ (ran _ _ l)
      ((w i hi _ (ran _ _ h)).mp h) ((w i hi _ (ran _ _ l)).mp l),fun _ h l => ?_⟩
    have az := (u _ (d.trans hs h)).mpr (PSet.subset_iff.mpr l)
    obtain ⟨_,hi,t⟩ := r _ az
    exact ⟨_,hi,(w _ hi _ az).mpr t⟩

end IU1794.Extension.Internal.Ordinary.Total
end

import IU11122AtomTierPrefixes

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T I f E U W C n e q : V.obj} {m : N V}

/-- The points of mass strictly above 1/m form a set of V with
an internal injection into m. The probability on the signed
carrier is arbitrary and no standardness of omega is required. -/
theorem point_atom_tier_bound (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) (m : N V) (hm : 0 < m) :
    ∃ T, (∀ z, V.mem z T ↔ V.mem z S ∧ V.mem (frac 1 m) (V.app η (V.singleton z))) ∧
      V.AtMost T m.val := by
  obtain ⟨T,tier⟩ := point_mass_set hs rc pr (frac 1 m)
  refine ⟨T,tier,?_⟩
  have sub : V.sub T S := fun z hz => ((tier z).mp hz).1
  have no : ¬ V.AtMost (V.succ m.val) T := by
    rintro ⟨f,mf,inj⟩
    obtain ⟨E,me,ap,rows⟩ := tier_singleton_list hs rc sub mf inj
    apply no_heavy_list pr m hm me ap
    intro i ni hi
    rw [(rows i ni).1 hi]
    exact ((tier _).mp (mf.2 i hi).1).2
  obtain ⟨a,_,mem,le⟩ := below_cardinal (num_card V (V.laws.infinity.1.2 _ m.num)) no
  rcases (V.mem_succ _ _).mp mem with lt|eq
  · exact ZFCModel.trans le (sub_bound ((num_card V m.num).1.1 _ lt))
  exact eq ▸ le

end
end IU11122

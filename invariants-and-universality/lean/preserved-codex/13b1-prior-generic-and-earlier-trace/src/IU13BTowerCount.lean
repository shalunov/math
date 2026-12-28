import IU13BTowerDictionary

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


theorem dictionary (m : M.Map d F M.omega) (κ μ P : M.obj) :
    ∃ S, Dictionary M F d κ μ P S := by
  let D := M.power (M.power P)
  obtain ⟨W,t,b⟩ := count_words M
  obtain ⟨S,h⟩ := M.cut (M.power D) (push M.omega (push F (push d (push κ (push μ (M.env D))))))
    (fun s => ∃ v, ListsRow M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) v (s 0))
    (by unfold ListsRow Slice Spelling Big Rising Change; sets16410)
  change ∀ U, M.mem U S ↔ M.mem U (M.power D) ∧ ∃ v, ListsRow M M.omega F d κ μ D v U at h
  have e (U) : M.mem U S ↔ ∃ v, ListsRow M M.omega F d κ μ D v U := by
    refine ⟨fun j => ((h _).mp j).2, fun j => (h _).mpr ⟨?_,j⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,k⟩ := j
    exact (M.laws.power_spec _ _).mpr (fun _ i => ((k _).mp i).1)
  obtain ⟨_,r⟩ := M.relate S W (push M.omega (push F (push d (push κ (push μ (M.env D))))))
    (fun s => ListsRow M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 1) (s 0))
    (by unfold ListsRow Slice Spelling Big Rising Change; sets16410)
  change M.Rel S W _ (fun U v => ListsRow M M.omega F d κ μ D v U) at r
  refine ⟨S,ZFCModel.trans (disjoint_codes r ?_ (fun _ _ _ _ _ _ j y => j.unique m y)) b,e⟩
  intro U z
  obtain ⟨v,q⟩ := (e _).mp z
  refine ⟨v,(t _).mpr ?_,q⟩
  obtain ⟨n,_,_,a,c,_⟩ := q
  exact ⟨n,a,c⟩

end IU13B1.Towers

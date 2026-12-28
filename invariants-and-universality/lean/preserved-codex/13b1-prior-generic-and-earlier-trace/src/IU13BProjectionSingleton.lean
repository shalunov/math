import IU13BHullTail

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000


theorem one_tree (x₀ : real M x) (y : Baire M Y) : analyticSet M (M.singleton x) := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) Y (M.env x) (fun s => s 0 = s 2) (by int16410)
  change M.Rel _ _ R (fun z _ => z = x) at r
  refine ⟨Y,R,y,?_,r.1,?_⟩
  · intro z f u v n
    have e : z ≠ x := fun l => n ((r.2 _ _ u v).mpr l)
    have a : ∃ i, M.mem i M.omega ∧ ¬(M.mem i z ↔ M.mem i x) := by
      by_contra g
      apply e
      apply M.laws.ext
      intro i
      by_cases p : M.mem i M.omega
      · exact Classical.byContradiction fun h => g ⟨i,p,h⟩
      exact iff_of_false (fun a => p ((M.laws.power_spec _ _).mp u _ a))
        (fun a => p ((M.laws.power_spec _ _).mp x₀ _ a))
    obtain ⟨i,m,d⟩ := a
    refine ⟨M.succ i,i,M.laws.infinity.1.2 i m,m,?_⟩
    intro t g h j s _ k
    have q := (r.2 _ _ h j).mp k
    subst t
    exact d (s i ((M.mem_succ _ _).mpr (.inr rfl)))
  intro z
  rw [Sets.singleton,M.laws.pair_spec]
  constructor
  · intro t
    obtain rfl := t.elim id id
    obtain ⟨f,u,_⟩ := M.refl_bound M.omega
    have i := (y f).mpr u
    exact ⟨x₀,f,i,(r.2 _ _ x₀ i).mpr rfl⟩
  rintro ⟨u,f,i,v⟩
  exact .inl ((r.2 _ _ u i).mp v)

end IU13B1.Projection

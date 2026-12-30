import FirstJump.Internal.Estimates.Scatter
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing RR.Internal.Reading
variable {f : Fn M} {P : N M → Prop} {U : Real M → Prop}
  {i j k l b n : N M} {I J : Γ → N M}


def bundle (r t s u : Real M) := join (join (join r t) s) u

theorem lanes_join {r t s u z : Real M}
    (v : ∀ i, used i → bit z i = bit (bundle r t s u) (scatter l i)) :
    lane 0 z = r ∧ lane (S 1) z = t ∧ lane (S (S 1)) z = Exit.tail s l ∧ lane 1 z = u := by
  have q (a : N M) (e : a = 0 ∨ a = 1 ∨ a = S 1 ∨ a = S (S 1)) (i : N M) :
      bit (lane a z) i = bit (bundle r t s u) (scatter l (cp a i)) := by
    rw [lane_bit]
    exact v _ (by simp only [used,lo_cp,hi_cp]; exact ⟨trivial,e⟩)
  refine ⟨Real.by_bit fun i => ?_,Real.by_bit fun i => ?_,Real.by_bit fun i => ?_,
    Real.by_bit fun i => ?_⟩
  · rw [q 0 (.inl rfl)]
    simp only [scatter,lo_cp,hi_cp,ite_true,bundle]
    exact ((join_spec _ _ _).1).trans (((join_spec _ _ _).1).trans (join_spec _ _ _).1)
  · rw [q (S 1) (.inr (.inr (.inl rfl)))]
    simp only [scatter,lo_cp,hi_cp,ite_true,ite_false,sn,ne₂,bundle]
    exact ((join_spec _ _ _).1).trans (((join_spec _ _ _).1).trans (join_spec _ _ _).2)
  · rw [q (S (S 1)) (.inr (.inr (.inr rfl))),Exit.tail_bit]
    simp only [scatter,lo_cp,hi_cp,ite_false,sn,ne₃,ne₄,bundle]
    exact ((join_spec _ _ _).1).trans (join_spec _ _ _).2
  rw [q 1 (.inr (.inl rfl))]
  simp only [scatter,lo_cp,hi_cp,ite_true,ite_false,ne₁,bundle]
  exact (join_spec _ _ _).2

theorem repack {P : Real M → Real M → Real M → Real M → Prop}
    (t : Thin (fun z => P (lane 0 z) (lane (S 1) z) (lane (S (S 1)) z) (lane 1 z)) b)
    (l : N M) :
    Thin (fun y => ∃ r t s u, y = bundle r t s u ∧ P r t (Exit.tail s l) u) b := by
  apply partial_price (scatter_in l) usedD (scatter_injective l) t
  rintro _ ⟨r,t,s,u,rfl,p⟩ z v
  obtain ⟨k,g,d,w⟩ := lanes_join v
  rw [k,g,d,w]
  exact p

end FirstJump.Internal.Estimates

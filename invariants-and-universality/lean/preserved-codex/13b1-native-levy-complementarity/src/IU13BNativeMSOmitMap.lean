import IU13BNativeMSLastMap

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem measure_map_omits_last {k U n X Y X' μ η μ' p q : M.obj}
    (hU : Ultra M k U) (px : M.Map p X Y) (qx : M.Map q X' Y)
    (hX : ∀ a, M.mem a X ↔ M.Map a n k)
    (hX' : ∀ a, M.mem a X' ↔ M.Map a (M.succ n) k)
    (fil : PowerFilter M X μ) (scope : PowerScope M n k μ)
    (step : FiniteSuccSpec M n U μ X' μ') (pr : MeasuresBy M X Y μ η p)
    (compatible : ∀ a t, M.mem a X → M.mem t X' → M.sub a t →
      M.app q t = M.app p a)
    (prefix_exists : ∀ t, M.mem t X' → ∃ a, M.mem a X ∧ M.sub a t) :
    MeasuresBy M X' Y μ' η q := by
  intro D C dy e
  obtain ⟨K,hK⟩ := M.cut X (push p (M.env D))
    (fun s => ∃ b, M.atPair (s 1) (s 0) b ∧ M.mem b (s 2)) (by sets16410)
  change ∀ a, M.mem a K ↔ M.mem a X ∧ ∃ b, M.atPair p a b ∧ M.mem b D at hK
  have eq t : M.mem t C ↔ M.mem t X' ∧ ∃ a, M.mem a K ∧ M.sub a t := by
    rw [e]
    constructor
    · rintro ⟨tx,b,qb,db⟩
      obtain ⟨a,ax,at'⟩ := prefix_exists _ tx
      have eq := compatible _ _ ax tx at'
      exact ⟨tx,a,(hK _).mpr ⟨ax,b,((map_at qx qb).symm.trans eq) ▸ (px.2 _ ax).2,db⟩,at'⟩
    · rintro ⟨tx,a,ka,at'⟩
      obtain ⟨ax,b,pb,db⟩ := (hK _).mp ka
      have eq := compatible _ _ ax tx at'
      exact ⟨tx,b,(eq.trans (map_at px pb)) ▸ (qx.2 _ tx).2,db⟩
  exact (finite_last_unused hU fil hX scope hX' step (fun t ht => ((hK t).mp ht).1) eq).trans
    (pr _ _ dy hK)

end IU13B1.Large

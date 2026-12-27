import CrossDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L : M.obj} {Y : Set M.obj}

theorem filter_of_meeting (o : OrderOn M P L)
    (inP : ∀ x ∈ Y, M.mem x P) (ne : Y.Nonempty)
    (up : ∀ x y, x ∈ Y → M.mem y P → M.atPair L x y → y ∈ Y)
    (pairwise : ∀ x ∈ Y, ∀ y ∈ Y, common M P L x y)
    (met : ∀ D, DenseOn M P L D → ∃ x, M.mem x D ∧ x ∈ Y) : Meets M P L Y := by
  refine ⟨inP,ne,up,?_,met⟩
  intro x y hx hy
  obtain ⟨D,d⟩ := M.cut P (push P (push L (push x (M.env y))))
    (fun s => ¬common M (s 1) (s 2) (s 0) (s 3) ∨
      ¬common M (s 1) (s 2) (s 0) (s 4) ∨
      M.atPair (s 2) (s 0) (s 3) ∧ M.atPair (s 2) (s 0) (s 4)) (by unfold common; int16410)
  change ∀ t, M.mem t D ↔ M.mem t P ∧ (¬common M P L t x ∨ ¬common M P L t y ∨
    M.atPair L t x ∧ M.atPair L t y) at d
  have dense : DenseOn M P L D := by
    refine ⟨fun t h => ((d t).mp h).1,?_⟩
    intro t ht
    by_cases e : common M P L t x
    · obtain ⟨r,hr,b,j⟩ := e
      by_cases f : common M P L r y
      · obtain ⟨z,hz,k,l⟩ := f
        exact ⟨z,(d z).mpr ⟨hz,.inr (.inr ⟨o.transitive _ _ _ hz hr (inP x hx) k j,l⟩)⟩,
          o.transitive _ _ _ hz hr ht k b⟩
      exact ⟨_,(d r).mpr ⟨hr,.inr (.inl f)⟩,b⟩
    exact ⟨_,(d t).mpr ⟨ht,.inl e⟩,o.refl _ ht⟩
  obtain ⟨z,hz,k⟩ := met _ dense
  exact ⟨z,k,(((d z).mp hz).2.resolve_left (not_not.mpr (pairwise z k x hx))).resolve_left
    (not_not.mpr (pairwise z k y hy))⟩

end IU13B2.Dyadic.Cross

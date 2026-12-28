import IU13BNativeMSSelector

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem exact_prefix_graph {n k t : M.obj} (tm : M.Map t (M.succ n) k) :
    ∃ a, M.Map a n k ∧ M.sub a t := by
  have s : M.sub n (M.succ n) := fun _ h => (M.mem_succ _ _).mpr (.inl h)
  obtain ⟨a,am,eq⟩ := restrict_model_word tm s
  refine ⟨a,am,fun z hz => ?_⟩
  obtain ⟨i,hi,b,_,rfl⟩ := am.1 _ hz
  have h := (eq _ hi).symm.trans (map_at am hz)
  exact h ▸ (tm.2 _ (s _ hi)).2

theorem selector_omits_last_join {k U n m f X X' Y μ μ' η p q : M.obj}
    (hU : Ultra M k U) (fm : M.Map f m n)
    (xp : ∀ a, M.mem a X ↔ M.Map a n k)
    (x' : ∀ a, M.mem a X' ↔ M.Map a (M.succ n) k)
    (yp : ∀ a, M.mem a Y ↔ M.Map a m k)
    (mp : M.Map p X Y) (mq : M.Map q X' Y)
    (p_read : ∀ a, M.mem a X → WordReindex M m f a (M.app p a))
    (q_read : ∀ t, M.mem t X' → WordReindex M m f t (M.app q t))
    (fil : PowerFilter M X μ) (scope : PowerScope M n k μ)
    (step : FiniteSuccSpec M n U μ X' μ') (pr : MeasuresBy M X Y μ η p) :
    MeasuresBy M X' Y μ' η q := by
  apply measure_map_omits_last hU mp mq xp x' fil scope step pr
  · intro a t ax tx at'
    apply model_word_eq_of_eval ((yp _).mp (mq.2 _ tx).1) ((yp _).mp (mp.2 _ ax).1)
    intro u ui
    rw [q_read _ tx _ ui,p_read _ ax _ ui]
    exact map_at ((x' _).mp tx) (at' _ (((xp _).mp ax).2 _ (fm.2 _ ui).1).2)
  · intro t ht
    obtain ⟨a,am,at'⟩ := exact_prefix_graph ((x' _).mp ht)
    exact ⟨a,(xp _).mpr am,at'⟩

theorem selector_keeps_last_join {k U n m f f' X Y X' Y' μ η μ' η' p q : M.obj}
    (hU : Ultra M k U) (fm : M.Map f m n) (f'last : M.app f' m = n)
    (f'same : ∀ u, M.mem u m → M.app f u = M.app f' u)
    (xp : ∀ a, M.mem a X ↔ M.Map a n k)
    (yp : ∀ a, M.mem a Y ↔ M.Map a m k)
    (x' : ∀ a, M.mem a X' ↔ M.Map a (M.succ n) k)
    (y' : ∀ a, M.mem a Y' ↔ M.Map a (M.succ m) k)
    (mp : M.Map p X Y) (mq : M.Map q X' Y')
    (p_read : ∀ a, M.mem a X → WordReindex M m f a (M.app p a))
    (q_read : ∀ t, M.mem t X' → WordReindex M (M.succ m) f' t (M.app q t))
    (Fx : PowerFilter M X μ) (Fy : PowerFilter M Y η)
    (Sx : PowerScope M n k μ) (Sy : PowerScope M m k η)
    (stepx : FiniteSuccSpec M n U μ X' μ') (stepy : FiniteSuccSpec M m U η Y' η')
    (pr : MeasuresBy M X Y μ η p) : MeasuresBy M X' Y' μ' η' q := by
  apply measure_map_keeps_last hU mp mq xp yp x' y' Fx Fy Sx Sy stepx stepy pr
  intro a b t t' ax _ tx ty ap ap'
  apply model_word_eq_of_eval ((y' _).mp (mq.2 _ tx).1) ((y' _).mp ty)
  intro u ui
  rw [q_read _ tx _ ui]
  rcases (M.mem_succ _ _).mp ui with um|rfl
  · rw [←f'same _ um]
    have ea := map_at ((x' _).mp tx) (ap.1 _ (((xp _).mp ax).2 _ (fm.2 _ um).1).2)
    have et := map_at ((y' _).mp ty) (ap'.1 _ (((yp _).mp (mp.2 _ ax).1).2 _ um).2)
    exact ea.trans ((p_read _ ax _ um).symm.trans et.symm)
  · rw [f'last,map_at ((x' _).mp tx) ap.2,map_at ((y' _).mp ty) ap'.2]

end IU13B1.Large

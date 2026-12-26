import Atom224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

variable [Logic M] [Moves M] {T U : M.obj}

theorem common (ad : AD M) (u : UF M T U) (B : M.obj) :
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C → ∀ n : N M,
      M.mem n.v (read M B t) ↔ M.mem (col M T B n.v) U := by
  obtain ⟨i,h⟩ := atom ad u (index_maps T U B)
  let A := col M T B i.v
  have l (t) : M.mem t A ↔ M.mem t T ∧ M.mem i.v (read M B t) :=
    on_iff _ (Logic.mem (Logic.fixed i.v) (Logic.get (Logic.fixed B) Logic.root)) _
  have d : ∃ Y, M.mem Y U ∧ ∀ t, M.mem t Y → (M.mem i.v (read M B t) ↔ M.mem A U) := by
    by_cases a : M.mem A U
    · exact ⟨A,a,fun t ht => iff_of_true ((l t).mp ht).2 a⟩
    exact ⟨_,(u.dec A (fun t ht => ((l t).mp ht).1)).mpr a,fun t ht =>
      let b := (minus _ _ _).mp ht
      iff_of_false (fun k => b.2 ((l t).mpr ⟨b.1,k⟩)) a⟩
  obtain ⟨Y,y,w⟩ := d
  refine ⟨_,u.meet _ _ h y,fun t ht n => ?_⟩
  obtain ⟨a,b⟩ := (on_iff _ (Logic.mem Logic.root (Logic.fixed Y)) _).mp ht
  obtain ⟨v,e⟩ := (fiber_mem _ _ _ _).mp a
  rw [indices,lookup (indexV T U B) v] at e
  apply Classical.byContradiction; intro j
  have r := (error_mem T U B t n.v).mpr ⟨n.ok,j⟩
  have m := first_min (Z:=errors M T U B t) (fun _ h => ((error_mem _ _ _ _ _).mp h).1)
    (fun f => M.empty_spec _ (f ▸ r))
  have k := m.1
  rw [e] at k
  exact ((error_mem _ _ _ _ _).mp k).2 (w t b)

theorem queries (ad : AD M) (u : UF M T U) (I J G a f L e : M.obj)
    (he : ∀ s, Query M I J s → ∃ n : N M, read M e n.v = s) :
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C → ∀ s, Query M I J s →
      (M.mem (probe M I G a f t s M.empty) L ↔
       M.mem (onSet M T fun v => M.mem (probe M I G a f v s M.empty) L) U) := by
  let B := board M I G a f L e T
  obtain ⟨C,h,k⟩ := common ad u B
  refine ⟨C,h,fun t ht s hs => ?_⟩
  obtain ⟨n,rfl⟩ := he s hs
  have z := k t ht n
  unfold B at z
  rw [board_read _ _ _ _ _ _ (u.sub _ h _ ht)] at z
  refine z.trans (iff_of_eq (congrArg (fun X => M.mem X U) ?_))
  apply M.ext; intro v
  rw [col,on_iff _ (Logic.mem (Logic.fixed n.v) (Logic.get (Logic.fixed B) Logic.root)),
    on_iff _ (Logic.mem (probeV I G a f Logic.root (Logic.fixed (read M e n.v)) M.empty)
      (Logic.fixed L))]
  exact and_congr_right fun hv => board_read _ _ _ _ _ _ hv n

end IU224

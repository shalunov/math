import S223Closure
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def Factor (M : Model.{u}) (I a Y F : M.obj) :=
  Head M I F ∧ ∃ G, OneOutput M F G ∧
    Typical M I (fun r => Output M I a Y r = Output M F a G r)

theorem d_factor (I a Y : M.obj) {f : Γ → M.obj} (v : V A f) :
    D A (fun t => Factor M I a Y (f t)) := by
  unfold Factor OneOutput DegreesAt ArrayOf Output
  cp223

theorem card_mono (h : FiniteIn M F) (u : M.sub K F) : card M K ≤ card M F := by
  apply (total _ _).resolve_right
  intro e
  obtain ⟨g,p⟩ := (card_spec h).1
  have s := fin_sub h u
  obtain ⟨x,hx⟩ := (card_nonempty s).mpr (llt (zle _) e)
  apply (card_spec s).2 _ e
  obtain ⟨b,v⟩ := seq_exists M (f:=fun j =>
    if M.mem (read M g j.v) K then read M g j.v else x) (by cp223)
  refine ⟨b,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨j,hj,rfl⟩ := (p _).mp (u _ hz)
    exact ⟨j,hj,(v j).trans (ite_eq_left hz)⟩
  rintro ⟨j,_,rfl⟩
  rw [v]
  split
  · assumption
  · exact hx

/-- Minimum over internal cardinalities of actual finite degree graph
factors. Proper submasks cannot be factors, including at nonstandard size. -/
theorem minimal_factor (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (a : M.obj) :
    ∃ F, Factor M I a Y F ∧ ∀ K, M.sub K F → Factor M I a Y K → K = F := by
  let P := fun n => ∃ F, Factor M I a Y F ∧ card M F = n
  have d : D (base M) (fun t => P (asN M t)) := by
    unfold P
    repeat' first | with_reducible apply d_factor | with_reducible apply d_card | cp223step
  obtain ⟨J,G,h,g,v⟩ := fair_restriction ad c y a
  obtain ⟨_,⟨F,f,rfl⟩,min⟩ := least (P:=P) d ⟨_,J,⟨h,G,g,v⟩,rfl⟩
  refine ⟨F,f,fun K u k => same_size_sub k.1.2 f.1.2 ?_ u⟩
  exact (card_mono f.1.2 u).resolve_right (fun e => min _ e ⟨K,k,rfl⟩)

theorem pasted_draw (_s : M.sub K F) (a r t : M.obj) :
    draw M F a (splice M F K r t) =
      IU221FO.paste M F K (draw M K a r) (draw M F a t) := by
  apply array_eq (drawn _ _ _ _) (IU221FO.pasted _ _ _ _ _)
  intro j hj
  unfold X
  rw [splice_at hj]
  split
  next v => exact (array_read (drawn _ _ _ _) v).symm
  next => exact (array_read (drawn _ _ _ _) hj).symm

theorem insert_map (g : OneOutput M F G) (s : M.sub K F) (a t : M.obj) :
    ∃ B, OneOutput M K B ∧ ∀ r,
      Output M K a B r = Output M F a G (splice M F K r t) := by
  obtain ⟨Z,_,q⟩ := quotient M
  obtain ⟨L,f,w⟩ := total_graph q g
  obtain ⟨B,b,p⟩ := IU221FO.graph_paste f K (draw_degrees M F a t)
  refine ⟨B,fun u e => (q _).mp (b.2 u e),fun r => ?_⟩
  unfold Output
  rw [p _ (draw_degrees _ _ _ _),← pasted_draw s,w _ (draw_degrees _ _ _ _)]

end IU223FO.Slice

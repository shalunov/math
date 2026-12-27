import S223Single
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

theorem erase_reader (ad : AD M) (c : CountableIn M F) (hi : M.mem i F)
    (s : Complement M F (single M i) K) (g : OneOutput M F G)
    (v : Typical M F (fun r => ¬Cone M (X M a r i) (Output M F a G r))) :
    (∃ B, OneOutput M K B ∧ Typical M F (fun r => Output M F a G r = Output M K a B r))
    ∨ ObstructedOne M := by
  apply or_iff_not_imp_right.mpr
  intro no
  have sec := sections_of_ad M ad
  have l := retained s
  have comp := omitted hi s
  have u := (section_iff sec c l comp (P:=fun r =>
    ¬Cone M (X M a r i) (Output M F a G r)) (by unfold X row Output; cp223)).mp v
  let P := fun r t => Typical M (single M i) (fun w =>
      Output M F a G (splice M F K r w) = Output M F a G (splice M F K r t))
  have double : Typical M K (fun r => Typical M (single M i) (P r)) := by
    apply u.imp
    intro r _ h
    obtain ⟨d,e⟩ := (frozen_constant ad g hi s a r h).resolve_right no
    exact e.imp fun _ _ f => e.imp fun _ _ z => z.trans f.symm
  have back := reverse_sections sec c l comp P (by unfold P Output; cp223) double
  obtain ⟨t,_,m⟩ := witness (finite_countable (single_fin _ _)) back
  obtain ⟨B,b,eq⟩ := insert_map g l a t
  refine ⟨B,b,?_⟩
  apply (section_iff sec c l comp (P:=fun r => Output M F a G r = Output M K a B r)
    (by unfold Output; cp223)).mpr
  apply m.imp
  intro r _ h
  apply h.imp
  intro w _ z
  have k : Output M K a B (splice M F K r w) = Output M K a B r := by
    unfold Output; rw [keep_draw l]
  rw [k,eq]
  exact z

theorem computed_or_drop (ad : AD M) (c : CountableIn M F) (hi : M.mem i F)
    (g : OneOutput M F G) (a : M.obj) :
    Typical M F (fun r => Cone M (X M a r i) (Output M F a G r)) ∨
    (∃ B, OneOutput M (erase M F i) B ∧ Typical M F (fun r =>
      Output M F a G r = Output M (erase M F i) a B r)) ∨ ObstructedOne M := by
  let P := fun r => Cone M (X M a r i) (Output M F a G r)
  have flip (r t) (_ : Rows M F r) (_ : Rows M F t) (k : FlipPair M F r t) : P r ↔ P t := by
    have eq : degree (X M a r i) = degree (X M a t i) := jcong rfl (tail_degree (k i hi))
    unfold P Output
    rw [← lower_degree,← lower_degree,eq,flip_draw k]
  rcases zero_one_of_ad M ad c P (by unfold P X row Output; cp223) flip with yes|neg
  · exact .inl yes
  have w : Typical M F (fun r => ¬P r) :=
    neg.subset (fun _ _ e => byContradiction e)
  exact .inr (erase_reader ad c hi (diff_spec _ _ _) g w)

theorem subfactor (h : Head M I F) (e : M.sub K F) (f : FiniteIn M K)
    (u : Typical M I (fun r => Output M I a Y r = Output M F a G r))
    (b : OneOutput M K W)
    (p : Typical M F (fun r => Output M F a G r = Output M K a W r)) :
    Factor M I a Y K := by
  refine ⟨⟨fun j hj => h.1 _ (e j hj),f⟩,W,b,?_⟩
  have w : Typical M I (fun r => Output M F a G (restrict M F r) =
      Output M K a W (restrict M F r)) := pull_null h.1 p
  apply (typical_pair u w).imp
  rintro r _ ⟨v,t⟩
  apply v.trans
  unfold Output at t
  rwa [restricted_draw (fun _ a => a),restricted_draw e] at t

end IU223FO.Slice

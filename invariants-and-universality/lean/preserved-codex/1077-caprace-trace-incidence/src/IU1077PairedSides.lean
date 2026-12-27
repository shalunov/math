import IU1077SeamRoutes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)

open scoped Classical
noncomputable section

theorem reverse_injective : Function.Injective D.reverseArrow :=
  Function.Involutive.injective D.reverse_reverse

def freq (l : List (Port f)) (e : D.Arrow) := (D.outline l).count e

theorem freq_join (l m) (e : D.Arrow) :
    D.freq (l ++ m) e = D.freq l e + D.freq m e := by
  simp only [freq,outline,List.map_append,List.count_append]

theorem freq_turn (l : List (Port f)) (e : D.Arrow) :
    D.freq (turn l) (D.reverseArrow e) = D.freq l e := by
  have ht : D.outline (turn l) = (D.outline l).reverse.map D.reverseArrow := by
    simp only [turn,outline,List.map_reverse,List.map_map]; rfl
  rw [freq,ht,List.count_map_of_injective _ _ D.reverse_injective,List.count_reverse]
  rfl

theorem freq_pair (a : Port f) (e : D.Arrow) :
    D.freq [a,mate a] e = D.freq [a,mate a] (D.reverseArrow e) := by
  have he : turn [a,mate a] = [a,mate a] := by simp [turn]
  have h := D.freq_turn [a,mate a] e
  rw [he] at h; exact h.symm

theorem seam_counts {l : List (Port f)} (hl : Stitched f l) (e : D.Arrow) :
    D.freq l e = D.freq l (D.reverseArrow e) := by
  induction hl with
  | empty => simp [freq,outline]
  | stitch p q a _ _ ih =>
    change D.freq (p ++ ([a,mate a] ++ q)) e = D.freq (p ++ ([a,mate a] ++ q)) _
    rw [D.freq_join,D.freq_join,D.freq_join,D.freq_join,D.freq_pair]
    rw [D.freq_join,D.freq_join] at ih
    omega

theorem discard_stems (l : List (MarkedFace f x)) (hl : ∀ u ∈ l, u ∈ D.faces)
    (e : D.Arrow) :
    D.freq (l.flatMap MarkedFace.contour) e +
      D.freq (l.flatMap MarkedFace.rim) (D.reverseArrow e) =
    D.freq (l.flatMap MarkedFace.contour) (D.reverseArrow e) +
      D.freq (l.flatMap MarkedFace.rim) e := by
  induction l with
  | nil => simp [freq,outline]
  | cons a l ih =>
    have h := ih (fun _ hu => hl _ (List.mem_cons_of_mem _ hu))
    have hk : ∀ j, D.freq a.rear j = D.freq a.front j := by
      intro j; rw [freq,← D.banks _ (hl a (List.mem_cons_self ..))]; rfl
    have h₁ : D.freq (turn a.rear) e = D.freq a.front (D.reverseArrow e) := by
      have ht := D.freq_turn a.rear (D.reverseArrow e)
      rwa [reverse_reverse,hk] at ht
    have h₂ : D.freq (turn a.rear) (D.reverseArrow e) = D.freq a.front e := by
      rw [freq_turn,hk]
    simp only [List.flatMap_cons,MarkedFace.contour,freq_join,h₁,h₂]
    omega

theorem balanced (e : D.Arrow) :
    D.sides.count e = D.sides.count (D.reverseArrow e) := by
  have h := D.seam_counts D.sewn e
  rw [ports,D.freq_join,D.freq_join] at h
  have hk := D.discard_stems D.faces (fun _ ha => ha) e
  change D.freq D.ends e = D.freq D.ends (D.reverseArrow e)
  rw [ends,D.freq_join,D.freq_join]
  omega

theorem paired {e} (he : e ∈ D.sides) : D.reverseArrow e ∈ D.sides := by
  rw [← List.count_pos_iff,← D.balanced]
  exact List.count_pos_iff.mpr he

/-- Each face or exterior occurrence has exactly one opposite occurrence.
The list ignores the two traversals along the cut stems. -/
abbrev Position := Fin D.sides.length

theorem unique_partner (i : D.Position) :
    ∃! j : D.Position, D.sides.get j = D.reverseArrow (D.sides.get i) := by
  obtain ⟨j,hj⟩ := List.get_of_mem (D.paired (D.sides.get_mem i))
  exact ⟨j,hj,fun k hk => D.sides_nodup.get_inj_iff.mp (hk.trans hj.symm)⟩

def partner (i : D.Position) := (D.unique_partner i).choose

theorem partner_get (i : D.Position) :
    D.sides.get (D.partner i) = D.reverseArrow (D.sides.get i) :=
  (D.unique_partner i).choose_spec.1

theorem involution : Function.Involutive D.partner := by
  intro i
  apply D.sides_nodup.get_inj_iff.mp
  rw [D.partner_get,D.partner_get,reverse_reverse]

theorem partner_ne (i : D.Position) : D.partner i ≠ i := by
  intro h
  exact D.reverse_ne _ ((D.partner_get i).symm.trans (congrArg D.sides.get h))

theorem partner_incidence (i : D.Position) :
    let a := D.sides.get i
    let b := D.sides.get (D.partner i)
    D.readArrow b = flip f (D.readArrow a) ∧ D.tail b = D.tip a ∧ D.tip b = D.tail a := by
  dsimp only
  rw [D.partner_get]
  exact ⟨D.reverse_label _,rfl,D.tip_reverse _⟩

end
end Pattern
end Sewing
end IU1077.Cap.Development.Incidence

import IU1077MarkedFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


def ports := D.faces.flatMap MarkedFace.contour ++ turn D.boundary
theorem sewn : Stitched f D.ports := D.sewing

/-- Pointwise counterparts along a cut. The same prefix length
specifies the position on both banks. -/
def Bank (a b : Port f) := ∃ u ∈ D.faces, (a,b) ∈ u.front.zip u.rear

theorem zipped {p q : List (Port f)} (h : labels p = labels q) :
    ∀ a b, (a,b) ∈ p.zip q → a.dart = b.dart := by
  induction p generalizing q with
  | nil => simp
  | cons e p ih =>
    cases q with
    | nil => simp
    | cons t q =>
      change e.dart :: labels p = t.dart :: labels q at h
      obtain ⟨he,ht⟩ := List.cons.inj h
      intro a b hab
      rcases List.mem_cons.mp hab with hab|hab
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
        exact he
      exact ih ht _ _ hab

theorem Bank.same {D : Pattern P} {a b : Port f} (h : D.Bank a b) : a.dart = b.dart := by
  obtain ⟨u,_,hu⟩ := h
  exact zipped (u.front_label.trans u.rear_label.symm) _ _ hu

/-- The quotient also sews the two banks of every original stem.
The involution already pairs the two ports of a stitching seam. -/
inductive Weld : Port f → Port f → Prop
  | parallel {a b} : D.Bank a b → Weld a b
  | opposite {a b} : D.Bank a b → Weld (mate a) (mate b)

theorem Weld.same {D : Pattern P} {a b} (h : D.Weld a b) : a.dart = b.dart := by
  cases h with
  | parallel h => exact h.same
  | opposite h => exact congrArg (flip f) h.same

theorem Weld.both {D : Pattern P} {a b} (h : D.Weld a b) : D.Weld (mate a) (mate b) := by
  cases h with
  | parallel h => exact .opposite h
  | opposite h => rw [mate_mate,mate_mate]; exact .parallel h

abbrev Arrow := Quot D.Weld
def arrow (a : Port f) : D.Arrow := Quot.mk _ a
def reverseArrow : D.Arrow → D.Arrow := Quot.map mate (fun _ _ h => h.both)
def readArrow : D.Arrow → Dart f := Quot.lift Port.dart (fun _ _ h => h.same)
def outline (l : List (Port f)) : List D.Arrow := l.map D.arrow

theorem read_outline (l) : (D.outline l).map D.readArrow = labels l := by
  rw [outline,List.map_map]; rfl

theorem reverse_reverse (a : D.Arrow) : D.reverseArrow (D.reverseArrow a) = a := by
  induction a using Quot.inductionOn with
  | _ a => exact congrArg D.arrow (mate_mate a)

theorem reverse_label (a : D.Arrow) : D.readArrow (D.reverseArrow a) = flip f (D.readArrow a) := by
  induction a using Quot.inductionOn with | _ a => rfl

theorem reverse_ne (a : D.Arrow) : D.reverseArrow a ≠ a :=
  fun h => flip_ne (D.readArrow a) ((D.reverse_label a).symm.trans (congrArg D.readArrow h))

theorem sew_lists {p q : List (Port f)} (h : labels p = labels q)
    (hb : ∀ a b, (a,b) ∈ p.zip q → D.Bank a b) : D.outline p = D.outline q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons => cases h
  | cons a p ih =>
    cases q with
    | nil => cases h
    | cons b q =>
      change a.dart :: labels p = b.dart :: labels q at h
      have he : D.arrow a = D.arrow b := Quot.sound
        (Weld.parallel (hb _ _ (List.mem_cons_self ..)))
      have ht := ih (List.cons.inj h).2 (fun _ _ k => hb _ _ (List.mem_cons_of_mem _ k))
      exact congrArg₂ List.cons he ht

theorem banks (u : MarkedFace f x) (hu : u ∈ D.faces) :
    D.outline u.front = D.outline u.rear :=
  D.sew_lists (u.front_label.trans u.rear_label.symm) (fun _ _ h => ⟨u,hu,h⟩)

theorem banks_turn (u : MarkedFace f x) (hu : u ∈ D.faces) :
    D.outline (turn u.front) = D.outline (turn u.rear) := by
  have hm (l : List (Port f)) : D.outline (turn l) = (D.outline l).reverse.map D.reverseArrow := by
    simp only [outline,turn,List.map_reverse,List.map_map]; rfl
  rw [hm,hm,D.banks _ hu]

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence

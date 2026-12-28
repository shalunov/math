import ExtensionExponent1636

/-! The defining universal property of the σ-algebra generated
by all rectangles. A countable family is coded by an internal relation
on the natural index set times the square. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def Section {U : Ultra A} (Z i x y : Obj U) := Edge Z i (opair x y)
def HasSet {U : Ultra A} (K M : Obj U) (P : Obj U → Obj U → Prop) :=
  ∃ T ∈ M, Sub T (product K K) ∧ ∀ x ∈ K, ∀ y ∈ K, Edge T x y ↔ P x y

structure RectangleSigma {U : Ultra A} (K M : Obj U) : Prop where
  subsets : ∀ T ∈ M, Sub T (product K K)
  rectangles : ∀ X Y, Sub X K → Sub Y K → product X Y ∈ M
  complements : ∀ T ∈ M, HasSet K M fun x y => ¬ Edge T x y
  unions : ∀ Z : Obj U, (∀ i ∈ naturals U, HasSet K M (Section Z i)) →
    HasSet K M fun x y => ∃ i ∈ naturals U, Section Z i x y

def Kunen {U : Ultra A} (K : Obj U) :=
  ∀ M, RectangleSigma K M → ∀ T, Sub T (product K K) → T ∈ M

theorem HasSet.transfer {U : Ultra A} {K M : Obj U} {P Q : Obj U → Obj U → Prop}
    (h : HasSet K M P) (e : ∀ x ∈ K, ∀ y ∈ K, P x y ↔ Q x y) : HasSet K M Q := by
  obtain ⟨T,ht,s,g⟩ := h
  exact ⟨T,ht,s,fun x hx y hy => (g x hx y hy).trans (e x hx y hy)⟩

theorem HasSet.mem {U : Ultra A} {K M T : Obj U} (h : HasSet K M (Edge T))
    (ht : Sub T (product K K)) : T ∈ M := by
  obtain ⟨R,hr,s,e⟩ := h
  suffices R = T by rwa [← this]
  refine Extension.ext U fun z => ?_
  by_cases hz : z ∈ product K K
  · obtain ⟨x,hx,y,hy,rfl⟩ := (prod_iff U ..).mp hz
    exact e x hx y hy
  · exact iff_of_false (mt (s z) hz) (mt (ht z) hz)

theorem sections (K : Obj U) {Q : Name A → Name A → Name A → A}
    (hi : ∀ x y, Stable (fun i => Q i x y))
    (hx : ∀ i y, Stable (fun x => Q i x y))
    (hy : ∀ i x, Stable (Q i x)) :
    ∃ Z : Obj U, ∀ i, obj U i ∈ naturals U →
      ∀ x, obj U x ∈ K → ∀ y, obj U y ∈ K →
      (Section Z (obj U i) (obj U x) (obj U y) ↔ U.holds (Q i x y)) := by
  let d (i z : Name A) := ⨆ x, ⨆ y, beq z (pair x y) ⊓ Q i x y
  let P (a b : Obj U) := U.holds (d (onto U a).choose (onto U b).choose)
  have hl (z) : Stable (fun i => d i z) := Stable.any fun x => Stable.any fun y =>
    (Stable.const _).and (hi x y)
  have hr (i) : Stable (d i) := Stable.any fun _ => Stable.any fun _ =>
    (Stable.eq _).and (Stable.const _)
  have e (i z) : P (obj U i) (obj U z) ↔ U.holds (d i z) := by
    have a := (eq_obj U).mp (onto U (obj U i)).choose_spec
    have b := (eq_obj U).mp (onto U (obj U z)).choose_spec
    exact ⟨fun h => U.up (hr _ _ _) (U.meet b (U.up (hl _ _ _) (U.meet a h))),
      fun h => U.up (hl _ _ _) (U.meet (U.up (revN le_rfl) a)
        (U.up (hr _ _ _) (U.meet (U.up (revN le_rfl) b) h)))⟩
  obtain ⟨Z,_,hz⟩ := relation U (naturals U) (product K K) d hl hr e
  refine ⟨Z,fun i ii x xi y yi => ?_⟩
  have hp := (pair_iff U ..).mpr ⟨xi,yi⟩
  rw [Section,hz,and_iff_right ii,and_iff_right hp,opair_at,e]
  refine iff_of_eq (congrArg U.holds (le_antisymm
    (iSup_le fun a => iSup_le fun b => ?_) (le_iSup_of_le x (le_iSup_of_le y
      (le_inf reflN le_rfl)))))
  rw [canonicalPair_beq_eq]
  exact (hy i x).move (revN (inf_le_left.trans inf_le_right))
    ((hx i b).move (revN (inf_le_left.trans inf_le_left)) inf_le_right)
end IU.Model1636.Extension

import Minima
import Labels
import Realize

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X} {I : Type u}

abbrev Families (I : Type u) := ↥(({∅} : Set (Set I))ᶜ)

theorem families_card (h : ℵ₀ ≤ #I) : #(Families I) = 2 ^ #I := by
  have inf : ℵ₀ ≤ #(Set I) := by rw [mk_set]; exact h.trans (cantor _).le
  let _ : Infinite (Set I) := aleph0_le_mk_iff.mp inf
  refine (mk_compl_of_infinite ({∅} : Set (Set I)) ?_).trans mk_set
  rw [mk_singleton]
  exact one_lt_aleph0.trans_le inf

/-- Each nonempty subset S has a presentation of size at most #I.
The label test below runs over the original fixed family. -/
theorem realize_subsets (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (s : I → Virtual.{u,x} F) (hi : ℵ₀ ≤ #I) (hs : ∀ i, #(s i).P ≤ #I)
    (sep : ∀ i j, Eqv F (s i).t (s j).t → i = j) (S : Families I) :
    ∃ a : Virtual.{u,x} (jump F), #a.P ≤ #I ∧
      ∀ i, HasLabel a (s i) ↔ i ∈ S.val := by
  have ne : S.val ≠ ∅ := S.property
  let _ : Nonempty S.val := (nonempty_iff_ne_empty.mpr ne).to_subtype
  obtain ⟨a,sz,exactA⟩ := realize_family F mF (fun i : S.val => s i.val) hi
    (mk_set_le _) (fun i => hs i.val)
  refine ⟨a,sz,fun i => (exactA _).trans ?_⟩
  constructor
  · rintro ⟨j,hj⟩
    exact sep _ _ hj ▸ j.property
  · intro hi
    exact ⟨⟨i,hi⟩,(s i).stable⟩

theorem labels_on_catalogue (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (s : I → Virtual.{u,x} F) (total : ∀ a : Virtual.{u,x} F, ∃ i, Eqv F a.t (s i).t)
    (a b : Virtual.{u,x} (jump F)) :
    Eqv (jump F) a.t b.t ↔ ∀ i, HasLabel a (s i) ↔ HasLabel b (s i) := by
  rw [labels_iff mF]
  refine ⟨fun h i => h _,fun h c => ?_⟩
  obtain ⟨i,eq⟩ := total c
  exact (label_congr mF a eq).trans ((h i).trans (label_congr mF b eq).symm)

/-- The chosen enumerations constitute an entire catalogue. The final
conjunct gives a *single* witness to the lower bound against every forcing. -/
theorem jump_catalogue (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (s : I → Virtual.{u,x} F) (hi : ℵ₀ ≤ #I) (hs : ∀ i, #(s i).P ≤ #I)
    (sep : ∀ i j, Eqv F (s i).t (s j).t → i = j)
    (total : ∀ a : Virtual.{u,x} F, ∃ i, Eqv F a.t (s i).t) :
    ∃ d : Catalogue.{u,x} (jump F), #d.I = 2 ^ #I ∧
      (∀ j, #(d.rep j).P ≤ #I) ∧
      ∃ a : Virtual.{u,x} (jump F), ∀ b : Virtual.{u,x} (jump F),
        Eqv (jump F) a.t b.t → #I ≤ max ℵ₀ (#b.P) := by
  choose r size read using realize_subsets mF s hi hs sep
  have inj (S T : Families I) (e : Eqv (jump F) (r S).t (r T).t) : S = T := by
    apply Subtype.ext
    ext i
    exact (read S i).symm.trans (((labels_on_catalogue mF s total _ _).mp e i).trans (read T i))
  have onto (a : Virtual.{u,x} (jump F)) : ∃ S, Eqv (jump F) a.t (r S).t := by
    let U : Set I := {i | HasLabel a (s i)}
    have nu : U.Nonempty := by
      obtain ⟨b,hb⟩ := label_nonempty mF a
      obtain ⟨i,e⟩ := total b
      exact ⟨i,(label_congr mF a e).mp hb⟩
    let S : Families I := ⟨U,nu.ne_empty⟩
    exact ⟨S,(labels_on_catalogue mF s total a _).mpr fun i => (read S i).symm⟩
  let _ : Infinite I := aleph0_le_mk_iff.mp hi
  let T : Families I := ⟨univ,univ_nonempty.ne_empty⟩
  refine ⟨⟨Families I,r,inj,onto⟩,families_card hi,size,r T,fun b hb => ?_⟩
  exact label_bound mF b s sep fun i => label_transfer mF hb ((read T i).mpr (mem_univ i))

end
end Pins
#print axioms Pins.families_card
#print axioms Pins.realize_subsets
#print axioms Pins.jump_catalogue

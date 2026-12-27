import J821Greedy
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {s : Fn M} {a b B U C : Real M}
def Yes (s : Fn M) (i w : N M) :=
  ∀ x, InCyl x w → bit (answer s x) i = 1

theorem code_yes (h : Inside s) :
    ∃ U : Real M, ∀ a, Good s a → ∀ i, OpenAt U i a ↔ bit (answer s a) i = 1 := by
  have d : D (base M) (fun t => Yes s (lo (asN M t)) (hi (asN M t))) := by
    apply allR
    let t := (Num.norm (V.root M)).up
    let a := RV.view (V.last (base M))
    exact (inCylD a t.hi).imp ((bitD (answerD h a) t.lo).eq (Num.const _))
  obtain ⟨U,r⟩ := mark_set (Yes s) d
  refine ⟨U,fun a e i => ⟨?_,?_⟩⟩
  · rintro ⟨w,p,q⟩
    exact (r _ _).mp p a q
  · intro k
    obtain ⟨n,u⟩ := stable_bit h e i
    exact ⟨_,(r i (Cyl a n)).mpr (fun _ g => (u _ (agreeCyl g)).trans k),own a n⟩

/-- A bit is true on an open neighborhood intersected with the entire
dense domain. The second index in the union is redundant. -/
def restrictRow (U B : Real M) (i w : N M) :=
  if hi (hi i) = 0 then Mark U (lo i) w else Mark B (pred (hi (hi i))) w

theorem restrict_code (U B : Real M) :
    ∃ C : Real M, ∀ a b, Reads C a b → ∀ i, bit b i = 1 ↔ OpenAt U i a ∧ AllOpen B a := by
  have t : D (base M) (fun z => restrictRow U B (lo (asN M z)) (hi (asN M z))) := by
    unfold restrictRow
    have it (p q r : Prop) [Decidable p] : (if p then q else r) ↔ (p ∧ q) ∨ (¬p ∧ r) := by
      by_cases h : p <;> simp [h]
    simp only [it]
    jl
  obtain ⟨C,r⟩ := mark_set (restrictRow U B) t
  have left (i j) : ∀ a, OpenAt C (cp i (cp j 0)) a ↔ OpenAt U i a := by
    intro a
    simp only [OpenAt,r,restrictRow,hi_cp,lo_cp,ite_true]
  have right (i j k) : ∀ a, OpenAt C (cp i (cp j (S k))) a ↔ OpenAt B k a := by
    intro a
    simp only [OpenAt,r,restrictRow,hi_cp,ite_eq_right (sn _),pred_s]
  refine ⟨C,fun a b e i => ?_⟩
  rw [e]
  constructor
  · rintro ⟨j,q⟩
    exact ⟨(left _ _ _).mp (q 0),fun k => (right _ _ _ _).mp (q (S k))⟩
  · rintro ⟨u,v⟩
    refine ⟨0,fun k => ?_⟩
    rcases casesN k with rfl | ⟨l,rfl⟩
    · exact (left _ _ _).mpr u
    · exact (right _ _ _ _).mpr (v _)

theorem ext_one {a b : Real M} (e : ∀ i, bit a i = 1 ↔ bit b i = 1) : a = b :=
  Real.by_mem fun i => bit_one.symm.trans ((e i).trans bit_one)

/-- Category half of §8.2.1 on arbitrary models, including nonstandard
lengths, histories, codes and plays. -/
theorem printed_local_selection_category_821 (M : Model.{u}) (ad : AD M) (R : M.obj)
    (_typed : Typed M R) (total : Total M R) : CategoryPart M R := by
  obtain ⟨s,h,w⟩ := cat_strategy ad total
  obtain ⟨B,d,c⟩ := (both_banks h).2
  obtain ⟨U,e⟩ := code_yes h
  obtain ⟨C,t⟩ := restrict_code U B
  obtain ⟨G,g⟩ := graph_of_code C
  refine ⟨G,C,B,g,d,fun a b m r => ?_⟩
  have ok : Good s a := c a m
  have eq : b = answer s a := by
    apply ext_one
    intro i
    rw [t a b ((read_rel g.1).mp r),and_iff_left m,e _ ok]
  have l := w _ _ (left_in h a) (right_in h a) (follows_II h a)
  rw [reads_input h ok] at l
  rw [eq]
  exact l

#print axioms printed_local_selection_category_821
end IU821FO


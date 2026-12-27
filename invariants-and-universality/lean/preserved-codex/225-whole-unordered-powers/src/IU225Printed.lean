import IU225WeightGate
import IU222Printed

open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}} {A B : ListCode M} {F Q : M.obj} {q i : N M}

namespace Necessity

/-- The one-map projection is on the original chart, including the fixed
set contributed by an empty support. -/
theorem singleMap_of_ad (ad : AD M) : SingleMap M :=
  single_of_unordered ad (IU222FO.support_of_ad M ad).2.1

/-- On the native fair tape, a value below which the sampled row fails
to lie must belong to the fixed part. It cannot disappear on redraw. -/
theorem no_native_escape (ad : AD M) (h : IU222FO.unary M Q) (u : Real M) :
    ¬ NativeEscape M Q u := by
  obtain ⟨K,_,_,k⟩ := (IU222FO.support_of_ad M ad).1 Q h u M.empty
  let P := fun t : Real M =>
    let y := join u t
    let D := read M Q (degree y)
    M.sub K D ∧ ∀ d, M.mem d D → ¬ M.mem d K → IU222FO.Cone M y d
  have good : Full P := AEToFull.singleton_typical_to_full M.empty (P:=P) k
  intro bad
  obtain ⟨t,⟨x,hx,nx,miss⟩,v⟩ := inhabit (meet bad good)
  have old : M.mem (degree x) K := by
    apply Classical.byContradiction
    intro n
    obtain ⟨z,e,l⟩ := v.2 _ hx n
    exact nx (l.trans (sameDegree e))
  obtain ⟨_,absent,present⟩ := inhabit (meet miss good)
  exact absent (present.1 _ old)

/-- Eliminate the actual unary section of the frozen target block. -/
theorem no_obstruction (ad : AD M) : ¬ Obstruction A B F q i := by
  intro o
  obtain ⟨_,_,_,h,_,e,_⟩ := obstruction_section ad o
  exact no_native_escape ad h _ e

theorem no_blank (ad : AD M) (f : Arrow A B F) (p : Pushes A B F)
    (hq : Has B.dom q) : ¬ Blank A B F q := by
  intro b
  obtain ⟨_,_,o⟩ := blank_obstruction ad f p hq b
  exact no_obstruction ad o

/-- For an arbitrary RK graph, the fixed incidence table now has only
nonempty heads. Rank them and use the actual common-lower test. -/
theorem principal_of_ad (ad : AD M) (A B : ListCode M) : PrincipalExtraction A B := by
  intro F f p
  obtain ⟨H,h⟩ := positive_table ad f (fun _ hq => no_blank ad f p hq)
  exact Data.marked ⟨f,p,h⟩ (nativeTwoReals ad)

/-- The simultaneous unordered theorem also closes the independent
support-table route, with the same original graph and event tests. -/
theorem weights_of_push (ad : AD M) (f : Arrow A B F) (p : Pushes A B F) :
    ∃ w, Weights A B w := by
  apply Classical.byContradiction
  intro n
  exact (failure_witness ad f p n).1 (singleMap_of_ad ad)

end Necessity

/-- The full within-block matching equivalence on the original orbit law. -/
theorem rk_iff_match (ad : AD M) (A B : ListCode M) :
    RKImage A B ↔ ∃ U d, Match A B U d := by
  constructor
  · rintro ⟨F,f,p⟩
    obtain ⟨U,_,d,h⟩ := Necessity.principal_of_ad ad A B F f p
    exact ⟨U,d,Avoid.finish h⟩
  · rintro ⟨_,_,m⟩
    obtain ⟨F,f,k⟩ := receiver m
    exact ⟨F,f,m.pushes (Shuffle.transport A B) k⟩

/-- Least-Supports, Corollary 2.2.5, Products of finite unordered powers.
All lists and all positive block lengths are internal to the same model. -/
theorem printed_rweights_2_2_5 (M : Model.{u}) (ad : AD M) (A B : ListCode M) :
    (∃ F, Arrow A B F ∧ ∀ E : M.obj, Full (Pull A F E) ↔ Full (Event B E)) ↔
      ∃ w : Plan M, Weights A B w :=
  (rk_iff_match ad A B).trans (Necessity.matching_weights A B)

/-- Destination and contribution tables on the same lists. The alternatives
are zero, one and the entire source length. Totals count disjoint summands. -/
theorem printed_numeric_2_2_5 (M : Model.{u}) (ad : AD M) (A B : ListCode M) :
    RKImage A B ↔ ∃ d v, Numeric A B d v := by
  refine ⟨?_,Shuffle.sufficient_numeric⟩
  rintro ⟨_,f,p⟩
  exact (numeric_iff A B).mp (Necessity.weights_of_push ad f p)

/-- The numeric statement with the direction of the push, the permitted
base inequality, all three contributions and every total unfolded. -/
theorem products_of_finite_unordered_powers (M : Model.{u}) (ad : AD M)
    (A B : ListCode M) :
    (∃ F, Arrow A B F ∧ ∀ E : M.obj, Full (Pull A F E) ↔ Full (Event B E)) ↔
    ∃ d v : M.obj,
      (∀ p : N M, Has A.dom p →
        val M v p = 0 ∨
        (Has B.dom (val M d p) ∧ TLe (A.baseAt p) (B.baseAt (val M d p)) ∧
          (val M v p = 1 ∨ val M v p = A.len p))) ∧
      ∀ q : N M, Has B.dom q → Count (summands A d v q) (B.len q) :=
  printed_numeric_2_2_5 M ad A B

/-- Original internally countable domains may have arbitrary names.
The presentations preserve precisely the occupied indices, lengths and
parameters, including when either domain is empty. -/
theorem roster_rweights (M : Model.{u}) (ad : AD M) (R S : Roster M) :
    ∃ A B : ListCode M,
      (∀ i, Has A.dom i ↔ ∃ p, M.mem p R.domain ∧ R.name p = i) ∧
      (∀ p, M.mem p R.domain →
        A.len (R.name p) = asN M (read M R.size p) ∧
        A.baseAt (R.name p) = view M (read M R.param p)) ∧
      (∀ j, Has B.dom j ↔ ∃ q, M.mem q S.domain ∧ S.name q = j) ∧
      (∀ q, M.mem q S.domain →
        B.len (S.name q) = asN M (read M S.size q) ∧
        B.baseAt (S.name q) = view M (read M S.param q)) ∧
      (RKImage A B ↔ ∃ d v, Numeric A B d v) := by
  obtain ⟨A,h,k⟩ := R.present
  obtain ⟨B,s,t⟩ := S.present
  exact ⟨A,B,h,k,s,t,printed_numeric_2_2_5 M ad A B⟩

theorem printed_rweights (M : Model.{u}) : Printed225 M ∧ PrintedNumeric M :=
  ⟨printed_rweights_2_2_5 M,printed_numeric_2_2_5 M⟩

end IU225

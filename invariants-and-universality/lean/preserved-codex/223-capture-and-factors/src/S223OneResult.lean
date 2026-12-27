import S223Delete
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

/-- An internal minimum over degree graphs gives a reader unless there
is an obstruction with *exactly one* entry. No finite-slice or capture
hypothesis occurs. -/
theorem reader_or_one (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y) (a : M.obj) :
    (∃ F, Reads M I F a Y) ∨ ObstructedOne M := by
  apply or_iff_not_imp_right.mpr
  intro no
  obtain ⟨F,⟨f,G,g,u⟩,l⟩ := minimal_factor ad c y a
  have v := finite_countable f.2
  have dom (i) (hi : M.mem i F) :
      Typical M F (fun r => Cone M (X M a r i) (Output M F a G r)) := by
    rcases computed_or_drop ad v hi g a with q|⟨B,b,p⟩|bad
    · exact q
    · have t := head_erase f i
      have j : M.sub (erase M F i) F := fun _ h => ((erase_spec _ _ _ _).mp h).1
      have eq := l _ j (subfactor f j t.2 u b p)
      exact (((erase_spec _ _ _ _).mp (show M.mem i (erase M F i) by rwa [eq])).2 rfl).elim
    exact (no bad).elim
  have w := simultaneous_of_ad ad v v (fun i r => Cone M (X M a r i) (Output M F a G r))
    (by unfold X row Output; cp223) dom
  obtain ⟨B,_,r⟩ := singleton_map g
  refine ⟨F,lift_reader ad c f.1 g u ⟨⟨fun _ t => t,f.2⟩,B,?_⟩⟩
  exact w.imp fun t _ h => ⟨fun i => ⟨fun e => ⟨e,h i e⟩,And.left⟩,r a t⟩

/-- The exact common-lower clauses, or one internal atomless Borel
observation for which every paired oracle program fails. -/
theorem common_lower_or_one (ad : AD M) (c : CountableIn M I)
    (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    (∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Path.Conclusion M I J a H S₀) ∨ ObstructedOne M := by
  apply or_iff_not_imp_right.mpr
  intro no
  exact close_readers ad c q f a (fun j hj => (reader_or_one ad c (f j hj) a).resolve_right no)

end IU223FO.Slice

import P223Comparison
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- Interpret an arbitrary single-argument graph on an actual one-row draw. -/
theorem one_coordinate (h : isMap M Y) (x : Real M) (i : M.obj) :
    ∃ a W, Rows M (single M i) a ∧ OneOutput M (single M i) W ∧
      row M a i = x ∧ ∀ t, Output M (single M i) a W t = value Y x (row M t i) := by
  let L := single M i
  let a := rowsOf M L (fun _ => x)
  have r : RV (base M) (fun _ => x) := RV.const _
  have hi : M.mem i L := single_mem.mpr rfl
  have p : row M a i = x := row_rowsOf r hi
  let f := fun t => read M Y (read M t i)
  let W := array M (tupleBound M L) f
  have b : V (base M) f := by unfold f; cp223
  have v (t) (q : DegreesAt M L t) : read M W t = f t :=
    array_read (array_spec b) (tuple_bound q)
  refine ⟨a,W,rows_rowsOf r,?_,p,?_⟩
  · intro t k
    obtain ⟨z,e⟩ := k.2 i hi
    rw [v t k]
    unfold f
    rw [← e]
    exact h z
  intro t
  rw [Output,v _ (draw_degrees _ _ _ _)]
  unfold f
  rw [array_read (drawn _ _ _ _) hi,X,p]
  rfl

theorem reader_forces_charge (f : isMap M Y) (h : DiffuseLaw Y x)
    (t : ∀ I a W, CountableIn M I → Rows M I a → OneOutput M I W →
      ∃ F, Reads M I F a W) : charged Y x (degree x) := by
  let L := single M M.empty
  have c := finite_countable (single_fin M M.empty)
  obtain ⟨a,W,hr,w,p,v⟩ := one_coordinate f x M.empty
  obtain ⟨F,u,B,b⟩ := t L a W c hr w
  by_cases m : M.mem M.empty F
  · apply (charge_cone _ _ _).mpr
    intro n
    obtain ⟨r,_,l,k⟩ := witness c (typical_pair b n)
    have e := ((l.1 _).mp m).2
    rw [X,p,v] at e
    obtain ⟨y,hy,d⟩ := e
    exact k ⟨y,hy,(join_l _ _).trans d⟩
  have empty : ∀ i, ¬M.mem i F := fun i e => m ((single_mem.mp (u.1 _ e)) ▸ e)
  obtain ⟨r,_,z⟩ := witness c b
  obtain ⟨s,_,l,n⟩ := witness c (typical_pair b (h (Output M L a W r)))
  have d : draw M F a s = draw M F a r :=
    draw_congr fun i hi => (empty i hi).elim
  apply False.elim
  apply n
  rw [← v]
  apply (z.2 _).mp
  have e := (l.2 _).mpr rfl
  unfold Output at e ⊢
  rwa [d] at e

/-- The exact existing terminal with real supports. The parameter array a
remains unrestricted, so every originally coded row array is included. -/
def Whole (M : Model.{u}) :=
  ∀ I J a H, CountableIn M I → CountableIn M J → Family M I J H →
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ IU223FO.Path.Conclusion M I J a H S₀

theorem necessary (h : Whole M) : ¬ObstructedOne M := by
  rintro ⟨x,G,C,E,o⟩
  apply decode_on_positive o
  apply reader_forces_charge (descent_map x G E) (descent_diffuse o)
  intro I a W c _ w
  let J := single M M.empty
  let H := array M J (fun _ => W)
  have u (j) (hj : M.mem j J) : read M H j = W :=
    array_read (array_spec (V.const W)) hj
  have f : Family M I J H := by
    intro j hj
    rw [u j hj]
    exact w
  obtain ⟨S₀,s,_⟩ := h I J a H c (finite_countable (single_fin _ _)) f
  have hi : M.mem M.empty J := single_mem.mpr rfl
  have t := s.2 _ hi
  rw [u _ hi] at t
  exact ⟨_,t⟩

theorem whole_iff (M : Model.{u}) (ad : AD M) : Whole M ↔ ¬ObstructedOne M :=
  ⟨necessary,fun no => (common_lower_alternative M ad).resolve_right no⟩

theorem fixed_test (M : Model.{u}) (ad : AD M) :
    Whole M ↔ ∀ (Y : M.obj) (x : Real M), isMap M Y → DiffuseLaw Y x →
      charged Y x (degree x) := by
  rw [whole_iff M ad,fixed_failure_iff M ad]
  exact ⟨fun b Y x f h => byContradiction fun p => b ⟨Y,x,f,h,p⟩,
    fun b ⟨Y,x,f,h,p⟩ => p (b Y x f h)⟩

end IU223FO.Project

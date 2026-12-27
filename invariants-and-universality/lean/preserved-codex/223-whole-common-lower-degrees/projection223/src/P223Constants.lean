import P223Least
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

theorem constant_full (ad : AD M) (c : CountableIn M I)
    (p : Known M I a Y x) : Typical M I (fun t => Cone M x (Output M I a Y t)) :=
  (zero_one_of_ad M ad c (fun t => Cone M x (Output M I a Y t))
    (by unfold Output; cp223) (fun _ _ _ _ h => by unfold Output; rw [flip_draw h])).resolve_right p

def ContainsC (M : Model.{u}) (I a Y t : M.obj) :=
  ∀ d, C M I a Y d → Lower M d (Output M I a Y t)

/-- The first sample has an internally countable lower cone. After reversing
the two samples, positivity gives inclusion for the entire constant list
on one common domain, without intersecting over externally many degrees. -/
theorem contains_c (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y) (a : M.obj) :
    Typical M I (ContainsC M I a Y) := by
  let P := fun r t => ∀ x : Real M, Cone M x (Output M I a Y r) →
    Known M I a Y x → Cone M x (Output M I a Y t)
  have p : Typical M I (fun r => Typical M I (P r)) := by
    apply typical_all
    intro r _
    apply cone_all ad c (y _ (draw_degrees M I a r))
      (fun x t => Known M I a Y x → Cone M x (Output M I a Y t))
    · intro g; unfold Known Positive Output; cp223
    intro x _
    by_cases h : Known M I a Y x
    · exact (constant_full ad c h).imp fun _ _ v _ => v
    exact typical_all fun _ _ v => (h v).elim
  have u := two_arrays ad c c P
    (by intro Δ B r t v w; unfold P Known Positive Output; cp223)
    (by unfold P Known Positive Output; cp223) (by unfold P Known Positive Output; cp223) p
  apply u.imp
  intro t _ e d h
  obtain ⟨_,_,⟨x,rfl,b⟩,q⟩ := Path.pos_exists (Path.pos_inter h e)
  exact (lower_degree _ _).mpr (q x b ((C_degree x).mp h))

theorem enumerate_constants (ad : AD M) (c : CountableIn M I)
    (y : OneOutput M I Y) (a : M.obj) :
    ∃ g, IU222FO.Lists M g (fun x => C M I a Y (degree x)) := by
  obtain ⟨r,_,h⟩ := witness c (contains_c ad c y a)
  obtain ⟨g,s,l⟩ := lower_list (y _ (draw_degrees M I a r))
  let R := fun (i : N M) (x : Real M) => M.atPair g i.v x.v ∧ Known M I a Y x
  obtain ⟨w,p,q⟩ := list_of_relation R
    (by unfold R Sets.atPair Known Positive Output; cp223)
    (fun i _ _ u v => Real.ext (s.2 i _ _ u.1 v.1))
  refine ⟨w,p,fun x => ?_⟩
  rw [← q]
  constructor
  · intro e
    obtain ⟨i,t⟩ := (l x).mp ((lower_degree _ _).mp (h _ e))
    exact ⟨i,t,(C_degree _).mp e⟩
  exact fun ⟨_,v⟩ => (C_degree _).mpr v.2

/-- The degree itself witnesses the singleton criterion on a nonempty
least factor, and it misses every constant cone in the whole family. -/
def Sole (M : Model.{u}) (I J a H S₀ r : M.obj) :=
  ∀ j, M.mem j J → (∃ i, M.mem i (read M S₀ j)) →
    ∀ k, M.mem k J → ¬C M I a (read M H k) (Output M I a (read M H j) r)

theorem sole (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Factors M I J a H S₀) : Typical M I (Sole M I J a H S₀) := by
  unfold Sole
  apply simultaneous_of_ad ad c q
  · unfold C Lower Positive Output; cp223
  intro j hj
  by_cases h : ∃ i, M.mem i (read M S₀ j)
  · obtain ⟨i,hi⟩ := h
    have p := no_atom ad c (s.2 _ hj) hi
    have t := simultaneous_of_ad ad c q
      (fun k r => ¬C M I a (read M H k) (Output M I a (read M H j) r))
      (by unfold C Lower Positive Output; cp223)
      (fun k hk => escapes_constants ad c c p (f _ hk) a)
    exact t.imp fun _ _ v _ => v
  exact typical_all fun _ _ u => (h u).elim

theorem singleton_witness (h : Sole M I J a H S₀ r)
    (f : Family M I J H) (hj : M.mem j J) (u : ∃ i, M.mem i (read M S₀ j)) :
    Common M I a H (single M j) r := by
  obtain ⟨x,e⟩ := f _ hj _ (draw_degrees M I a r)
  refine ⟨_,⟨x,e.symm⟩,?_,fun v => h j hj u j hj (v _ (single_mem.mpr rfl))⟩
  intro k hk
  obtain rfl := single_mem.mp hk
  exact ⟨x,e,x,e,TLe.refl _⟩

end IU223FO.Project

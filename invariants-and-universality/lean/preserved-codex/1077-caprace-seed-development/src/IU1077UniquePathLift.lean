import IU1077ChamberProjection
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G] {f : E →* G}

/-- A structural reading of a path, independent of its chosen bracketing. -/
def Runs (f : E →* G) (y : Node f) : List (Dart f) → Node f → Prop
  | [],x => x = y
  | d::r,x => source f d = x ∧ Runs f y r (target f d)

theorem Runs.chain {x y z : Node f} {p q : List (Dart f)}
    (hp : Runs f y p x) (hq : Runs f z q y) : Runs f z (p++q) x := by
  induction p generalizing x with
  | nil =>
    change x = y at hp
    rw [hp,List.nil_append]
    exact hq
  | cons d p ih =>
    rw [Runs] at hp
    rw [List.cons_append,Runs]
    exact ⟨hp.1,ih hp.2⟩

theorem Travel.runs {x y : Node f} {p : List (Dart f)}
    (h : Travel f x y p) : Runs f y p x := by
  induction h with
  | idle => exact Eq.refl _
  | step => exact ⟨rfl,rfl⟩
  | chain _ _ ip iq => exact Runs.chain ip iq

theorem Runs.path {x y : Node f} {p : List (Dart f)}
    (h : Runs f y p x) : Travel f x y p := by
  induction p generalizing x with
  | nil => change x = y at h; rw [h]; exact .idle _
  | cons d p ih =>
    obtain ⟨e,s,g,rfl⟩ := every_dart f d
    rw [Runs] at h
    rw [← h.1]
    exact Travel.chain (.step e s g) (ih h.2)

theorem Travel.projected {x y : Node up} {p : List (Dart up)}
    (h : Travel up x y p) : Travel ρ (project x) (project y) (p.map projectEdge) := by
  induction h with
  | idle => exact .idle _
  | step e s g => exact .step e s (ρ g)
  | chain _ _ ip iq => rw [List.map_append]; exact .chain ip iq

theorem lift_unique {x y z : Node up} {p q : List (Dart up)}
    (hp : Travel up x y p) (hq : Travel up x z q)
    (he : p.map projectEdge = q.map projectEdge) : y = z ∧ p = q := by
  have a := hp.runs
  have b := hq.runs
  clear hp hq
  induction p generalizing x q with
  | nil =>
    cases q with
    | nil => rw [Runs] at a b; exact ⟨a.symm.trans b,rfl⟩
    | cons => contradiction
  | cons d p ih =>
    cases q with
    | nil => contradiction
    | cons e q =>
      rw [Runs] at a b
      rw [List.map_cons,List.map_cons,List.cons.injEq] at he
      have hd : project x = source ρ (projectEdge d) := by rw [← a.1,project_source]
      have hde : d = e := (covering hd).unique ⟨a.1,rfl⟩ ⟨b.1,he.1.symm⟩
      subst e
      obtain ⟨rfl,rfl⟩ := ih he.2 a.2 b.2
      exact ⟨rfl,rfl⟩

theorem lift_path {X Y : Node ρ} {p : List (Dart ρ)} (h : Travel ρ X Y p)
    (x : Node up) (hx : project x = X) :
    ∃ y q, project y = Y ∧ Travel up x y q ∧ q.map projectEdge = p := by
  induction h generalizing x with
  | idle => exact ⟨x,[],hx,.idle _,rfl⟩
  | step e s g =>
    obtain ⟨u,⟨hu,hg⟩,_⟩ := lift_frame hx
    subst x
    subst g
    exact ⟨_,_,rfl,.step e s u,rfl⟩
  | chain _ _ a b =>
    obtain ⟨y,p,hy,hp,rfl⟩ := a _ hx
    obtain ⟨z,q,hz,hq,rfl⟩ := b _ hy
    exact ⟨z,_,hz,.chain hp hq,List.map_append⟩

theorem Travel.translated {x y : Node f} {r : List (Dart f)} (g : G) (h : Travel f x y r) :
    Travel f (translate f g x) (translate f g y) (r.map (translateEdge f g)) := by
  induction h with
  | idle => exact .idle _
  | step e s a => exact .step e s (g*a)
  | chain _ _ ip iq => rw [List.map_append]; exact .chain ip iq

/-- Equivariance of the unique lifted path, including every intermediate
edge, for the genuine left translation action. -/
theorem lift_equivariant {x y : Node up} {r : List (Dart up)}
    (h : Travel up x y r) (g : E) :
    Travel up (translate up g x) (translate up g y) (r.map (translateEdge up g)) ∧
    (r.map (translateEdge up g)).map projectEdge =
      (r.map projectEdge).map (translateEdge ρ (ρ g)) := by
  refine ⟨h.translated g,?_⟩
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun d _ => (equivariant g x d).2

end Incidence

end
end IU1077.Cap.Development

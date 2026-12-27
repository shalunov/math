import S223Obstruction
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

theorem cone_join {x y : Real M} (a : Cone M x d) (b : Cone M y d) :
    Cone M (join x y) d := by
  obtain ⟨r,hr,k⟩ := a
  obtain ⟨t,ht,l⟩ := b
  exact ⟨r,hr,join_le k (l.trans ((degree_eq _ _).mp (ht.trans hr.symm)).1)⟩

theorem jointly {x y z : Real M}
    (a : Cone M (join x y) d) (b : Cone M (join x z) d) :
    Cone M (join x (join y z)) d := by
  obtain ⟨r,hr,u⟩ := b
  obtain ⟨t,ht,v⟩ := cone_join a (show Cone M z d from ⟨r,hr,(join_r _ _).trans u⟩)
  exact ⟨t,ht,(((degree_eq _ _).mp (assoc x y z)).1).trans v⟩

theorem combine (ad : AD M) (H : M.obj) (x : Real M)
    (u : AE M (fun y => Above H (join x y))) :
    AE M (fun z => ∀ d, M.mem d (out H x z) → Cone M (join x z) d) := by
  let P := fun y z => ∀ d, M.mem d (out H (join x y) z) → Cone M (join x y) d
  have v := exchange ad P (by unfold P out row; cp223) u
  apply (join_law ad (fun z => ∀ d, M.mem d (out H x z) → Cone M (join x z) d)
    (by unfold out merge row; cp223)).mpr
  apply (u.both v).imp
  rintro y ⟨a,b⟩
  apply (AE.both a b).imp
  rintro z ⟨l,r⟩ d hd
  apply jointly
  · exact l _ (by rwa [out_assoc] at hd)
  apply r
  rwa [← out_assoc,out,jcong (x:=x) rfl (comm z y)]

/-- This implication uses the two rebased *fixed* inputs, not the desired
random joined input. Both sides refer to the original one-row measure. -/
theorem split_slice (ad : AD M) (h : unary M H) (x : Real M)
    (u : AE M (fun y => Above (remove M H (core H x)) (join x y))) (i : M.obj) :
    FiniteIn M (core H x) ∧ DegreeSet M (core H x) ∧
    Typical M (single M i) (fun t =>
      let z := join x (row M t i)
      let B := read M H (degree z)
      M.sub (core H x) B ∧ ∀ d, M.mem d B → ¬M.mem d (core H x) → Cone M z d) := by
  obtain ⟨f,g,p⟩ := core_data ad h x
  refine ⟨f,g,?_⟩
  have z := p.both (combine ad _ x u)
  apply (ae_at i (fun y => M.sub (core H x) (out H x y) ∧
    ∀ d, M.mem d (out H x y) → ¬ M.mem d (core H x) → Cone M (join x y) d)).mp
  exact z.imp fun y e => ⟨e.1,fun d hd hn => e.2 _ ((remove_at _ _ _ _).mpr ⟨hd,hn⟩)⟩

/-- One K works for every site and it is the exact set of positive
occurrences. Failure yields a single coded analytic obstruction. -/
theorem canonical_slice_or_obstruction (ad : AD M) (h : unary M H) (x : Real M) :
    (∃ K, FiniteIn M K ∧ DegreeSet M K ∧ ∀ i,
      (∀ d, M.mem d K ↔ Positive M (single M i) (fun t =>
        M.mem d (read M H (degree (join x (row M t i)))))) ∧
      Typical M (single M i) (fun t =>
        let z := join x (row M t i)
        let B := read M H (degree z)
        M.sub K B ∧ ∀ d, M.mem d B → ¬ M.mem d K → Cone M z d)) ∨
    (∃ y : Real M, ∃ n G C E, Obstruction (join x y) n G C E) := by
  apply or_iff_not_imp_right.mpr
  intro no
  have f := removed h (core H x)
  have u : AE M (fun y => Above (remove M H (core H x)) (join x y)) := by
    apply (diffuse_rebase ad f x (remove_diffuse ad h x)).imp
    intro y q
    exact byContradiction fun bad => no ⟨y,obstruction ad f _ q bad⟩
  obtain ⟨p,g,_⟩ := split_slice ad h x u M.empty
  exact ⟨core H x,p,g,fun i => ⟨core_pos ad h x i,(split_slice ad h x u i).2.2⟩⟩

theorem finite_slices_or_obstruction (M : Model.{u}) (ad : AD M) :
    FiniteSlices M ∨ Obstructed M := by
  apply or_iff_not_imp_right.mpr
  intro no H h x i
  obtain ⟨K,f,g,v⟩ := (canonical_slice_or_obstruction ad h x).resolve_right
    (fun ⟨_,p⟩ => no ⟨_,p⟩)
  exact ⟨K,f,g,(v i).2⟩

end IU223FO.Slice

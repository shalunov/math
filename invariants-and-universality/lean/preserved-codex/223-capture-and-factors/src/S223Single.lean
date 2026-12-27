import S223Mask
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

def ObstructedOne (M : Model.{u}) :=
  ∃ x : Real M, ∃ G C E, Obstruction x 1 G C E

def UniqueValues (M : Model.{u}) (H : M.obj) :=
  ∀ (z : Real M) d e, M.mem d (read M H (degree z)) → M.mem e (read M H (degree z)) → d = e

theorem single_above (ad : AD M) (h : unary M H) (u : UniqueValues M H)
    (x : Real M) (d : Diffuse H x) : Above H x ∨ ObstructedOne M := by
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨n,B,C,E,o,s⟩ := obstruction_with_size ad h x d bad
  obtain ⟨z,e⟩ := s.choose
  have l := card_spec ((pruned h x (join x z)).1)
  change Size M (out (pruneBase x H) x z) (card M (out (pruneBase x H) x z)) at l
  rw [e] at l
  obtain ⟨g,v,k⟩ := size_bijection l
  have m : n ≤ 1 := by
    apply (total _ _).resolve_right
    intro a
    apply nz (M:=M)
    apply k _ _ a o.positive
    exact u (join x z) _ _ ((pruning _ _ _ _).mp ((v _).mpr ⟨1,a,rfl⟩)).1
      ((pruning _ _ _ _).mp ((v _).mpr ⟨0,o.positive,rfl⟩)).1
  have t : n = 1 := m.resolve_right (fun f =>
    ir _ (llt ((ltS.mp f)) o.positive))
  exact ⟨x,B,C,E,t ▸ o⟩

theorem one_slice (ad : AD M) (h : unary M H) (u : UniqueValues M H)
    (x : Real M) (i : M.obj) :
    Typical M (single M i) (fun t =>
      let z := join x (row M t i)
      let B := read M H (degree z)
      M.sub (core H x) B ∧ ∀ d, M.mem d B → ¬ M.mem d (core H x) → Cone M z d)
    ∨ ObstructedOne M := by
  apply or_iff_not_imp_right.mpr
  intro no
  have w := removed h (core H x)
  have k : UniqueValues M (remove M H (core H x)) := fun z d e a b =>
    u z d e ((remove_at _ _ _ _).mp a).1 ((remove_at _ _ _ _).mp b).1
  have p := diffuse_rebase ad w x (remove_diffuse ad h x)
  exact (split_slice ad h x (p.imp fun y q => (single_above ad w k _ q).resolve_right no) i).2.2

/-- Freeze the other coordinates and really insert the translated degree.
No values of G are inspected outside its degree-array domain. -/
theorem singleton_insert (g : OneOutput M F G) (a r i : M.obj) :
    ∃ H, unary M H ∧ UniqueValues M H ∧ ∀ z : Real M, ∀ d,
      M.mem d (read M H (degree z)) ↔ d = read M G (pasteDegree M F a r i (degree z)) := by
  let R := fun d => single M (read M G (pasteDegree M F a r i d))
  have v : V (base M) R := by unfold R single; cp223
  have e (z : Real M) : read M (array M (degreeSpace M) R) (degree z) = R (degree z) :=
    array_read (array_spec v) (degree_bound z)
  refine ⟨array M (degreeSpace M) R,fun z => ?_,fun z d b hd hb => ?_,fun z d => ?_⟩
  · rw [e]
    exact ⟨single_fin M _,single_degree (g _ (paste_degrees _ _ _ _ _ z))⟩
  · rw [e] at hd hb
    exact (single_mem.mp hd).trans (single_mem.mp hb).symm
  rw [e]; exact single_mem

theorem frozen_constant (ad : AD M) (g : OneOutput M F G) (hi : M.mem i F)
    (s : Complement M F (single M i) K) (a r : M.obj)
    (absent : Typical M (single M i) (fun t =>
      ¬Cone M (X M a (splice M F K r t) i) (Output M F a G (splice M F K r t)))) :
    (∃ d, Typical M (single M i) (fun t => Output M F a G (splice M F K r t) = d))
    ∨ ObstructedOne M := by
  obtain ⟨H,h,u,v⟩ := singleton_insert g a r i
  apply or_iff_not_imp_right.mpr
  intro no
  have a1 := (one_slice ad h u (row M a i) i).resolve_right no
  have eq (t d) : M.mem d (out H (row M a i) (row M t i)) ↔
      d = Output M F a G (splice M F K r t) := by
    rw [out,v,Output,redraw_splice s,draw_redraw]
  obtain ⟨t,_,l,b⟩ := witness (finite_countable (single_fin M i)) (typical_pair absent a1)
  let d := Output M F a G (splice M F K r t)
  have k : M.mem d (core H (row M a i)) := by
    apply byContradiction
    intro w
    apply l
    have y := b.2 d ((eq t d).mpr rfl) w
    rw [X,redraw_splice s,redraw_at hi,ite_eq_left rfl]
    unfold d at y
    rwa [redraw_splice s] at y
  exact ⟨d,a1.imp fun z _ e => ((eq z d).mp (e.1 _ k)).symm⟩

end IU223FO.Slice

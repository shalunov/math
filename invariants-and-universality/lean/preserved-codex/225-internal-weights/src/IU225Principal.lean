import IU225Fair
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {U K d : M.obj}

/-- The two one-coordinate consequences of the fair-law theorem used here.
Primeness is only requested on internal binary degree tests. -/
structure Marginal (B : ListCode M) : Prop where
  diffuse : ∀ y, B.Pos y → ∀ r : Real M, ¬ Full (fun t => sample B t y = degree r)
  prime : ∀ y, B.Pos y → ∀ E F : M.obj,
    Full (fun t => M.mem (sample B t y) E ∨ M.mem (sample B t y) F) →
    Full (fun t => M.mem (sample B t y) E) ∨ Full (fun t => M.mem (sample B t y) F)

def Hit (B : ListCode M) (y : N M) (a : M.obj) (n : N M) (r : Real M) :=
  ∃ i : N M, i < n ∧ sample B r y = get a (cp (lo y) i)

theorem hitCode (B : ListCode M) (y : N M) (a : M.obj) (n : N M) :
    ∃ E, ∀ r, M.mem (sample B r y) E ↔ Hit B y a n r := by
  obtain ⟨E,h⟩ := sep (M:=M) (M.power (M.power M.omega))
    (p:=fun z => ∃ i : N M, i < n ∧ z = get a (cp (lo y) i)) (by wfo)
  refine ⟨E,fun r => (h _).trans (and_iff_right ?_)⟩
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨v,rfl,_⟩ := (degree_spec _ _).mp hz
  exact (M.power_spec _ _).mpr v.sub

theorem Marginal.no_hit (m : Marginal B) {y : N M} (hy : B.Pos y) (a : M.obj)
    (n : N M) : ¬ Full (Hit B y a n) := by
  apply D.ind (r:=fun k => ¬ Full (Hit B y a k)) _ _ _ n
  · unfold Full Hit
    repeat' first | with_reducible apply budgetD | with_reducible apply coversD
                  | with_reducible apply sampleV | wstep
  · intro t
    exact m.diffuse y hy (B.baseAt (lo y)) (t.mono fun _ ⟨i,h,_⟩ => (lt0 i h).elim)
  intro k ih h
  obtain ⟨E,e⟩ := hitCode B y a k
  let z := get a (cp (lo y) k)
  have hz (r) : M.mem (sample B r y) (M.pair z z) ↔ sample B r y = z :=
    (M.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩
  have l := m.prime y hy E (M.pair z z) (h.mono (by
    rintro r ⟨i,hi,u⟩
    rcases ltS.mp hi with rfl|v
    · exact .inr ((hz _).mpr u)
    · exact .inl ((e _).mpr ⟨i,v,u⟩)))
  rcases l with v|v
  · exact ih ((full_congr e).mp v)
  have q := (full_congr hz).mp v
  by_cases w : ∃ r : Real M, degree r = z
  · obtain ⟨r,hr⟩ := w
    exact m.diffuse y hy r (q.mono fun _ h => h.trans hr.symm)
  exact m.diffuse y hy (B.baseAt (lo y)) (q.mono fun _ h => (w ⟨_,h⟩).elim)

/-- Principal auxiliary. A single representative of the old orbit suffices.
Only its restriction to the complementary positions is read. -/
def PrincipalOld (B : ListCode M) (K : M.obj) :=
  ∃ old : M.obj,
    (∀ y, B.Pos y → ¬ Has K y → ∃ x : Real M, get old y = degree x) ∧
    Full (fun r => ∃ h, Perm B h ∧ (∀ y, Has K y → h y = y) ∧
       ∀ y, B.Pos y → ¬ Has K y → sample B r y = get old (h y))

/-- The principal specialization of the compact-target forward data.
The two stabilizers have different fixed sets. -/
structure Marked (A B : ListCode M) (U K d : M.obj) : Prop where
  sub : ∀ x : N M, Has U x → A.Pos x
  target : ∀ y : N M, Has K y → B.Pos y
  stable : ∀ g, Perm A g → ∀ x, Has U x → Has U (g x)
  maps : ∀ x : N M, Has U x → Has K (val M d x)
  legal : ∀ x : N M, Has U x → Legal A B (lo x) (lo (val M d x))
  onto : ∀ y : N M, Has K y → ∃ x : N M, Has U x ∧ val M d x = y
  finite : ∀ y : N M, Has K y → Small (Fibre U d y)
  equiv : ∀ g, Perm A g → ∃ h, Perm B h ∧
    (∀ y, B.Pos y → ¬ Has K y → h y = y) ∧
    ∀ x, Has U x → val M d (g x) = h (val M d x)
  residual : PrincipalOld B K

theorem allMarked (m : Marginal B) (h : PrincipalOld B K) (y) (hy : B.Pos y) :
    Has K y := by
  apply Classical.byContradiction
  intro u
  obtain ⟨old,_,q⟩ := h
  apply m.no_hit hy old (B.len (lo y))
  apply q.mono
  rintro r ⟨g,v,_,e⟩
  have t := v.maps y hy
  have l := v.same y hy
  refine ⟨hi (g y),by rw [← l]; exact t.2.2,?_⟩
  have a : cp (lo y) (hi (g y)) = g y := by rw [← l]; exact t.1
  rw [a]; exact e y hy u

theorem Marked.finish (h : Marked A B U K d) (m : Marginal B) : Match A B U d := by
  have e := allMarked m h.residual
  refine ⟨h.sub,h.stable,fun x hx => h.target _ (h.maps _ hx),h.legal,
    fun y hy => h.onto y (e y hy),fun y hy => h.finite y (e y hy),?_⟩
  intro g hg
  obtain ⟨f,u,_,v⟩ := h.equiv g hg
  exact ⟨f,u,v⟩
end IU225

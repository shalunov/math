import CETagged
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {w v w' v' D : M.obj} {n i j k l : N M}

theorem axes (p : Tuple M D w) (q : Tuple M D v) (t : i ≠ j) :
    let R := joint M D D (marked i D w) (marked j D v)
    (∀ a, M.mem a (shape M D w) → M.atPair R a M.empty) ∧
    (∀ b, M.mem b (shape M D v) → M.atPair R M.empty b) := by
  intro R
  have H := in_joint (M:=M) D D (marked i D w) (marked j D v)
  have A := H.2.2.2 _ (stamp_real i (blank M))
  have B := H.2.2.2 _ (stamp_real j (blank M))
  rw [marked_top,mark_axis (Ne.symm t) q (.inr rfl)] at A
  rw [marked_top,mark_axis t p (.inr rfl)] at B
  constructor
  · intro a ha
    have u := ((mem_shape _ _ _).mp ha).1
    rw [← mark_shape i p] at ha
    obtain ⟨b,g⟩ := (projects H).1 _ ha
    have e := H.2.2.1 _ _ _ _ g A
    rw [cap_eq u,cap_symm,cap_eq (emsub _)] at e
    exact e
  intro b hb
  have u := ((mem_shape _ _ _).mp hb).1
  rw [← mark_shape j q] at hb
  obtain ⟨a,g⟩ := (projects H).2 _ hb
  have e := H.2.2.1 _ _ _ _ g B
  rw [cap_eq u,cap_symm,cap_eq (emsub _)] at e
  exact e

theorem axis_sub (p : Tuple M D w) (q : Tuple M D v) (p' : Tuple M D w') (q' : Tuple M D v')
    (t : i ≠ j) (u : k ≠ l) (a : shape M D w = shape M D w') (b : shape M D v = shape M D v') :
    M.sub (joint M D D (marked i D w) (marked j D v)) (joint M D D (marked k D w') (marked l D v')) := by
  have H := in_joint (M:=M) D D (marked k D w') (marked l D v')
  intro z hz
  apply ((mem_joint _ _ _ _ _).mp hz).2 _ (show Meets M D D (marked i D w) (marked j D v)
    (joint M D D (marked k D w') (marked l D v')) from ⟨H.1,H.2.1,H.2.2.1,?_⟩)
  intro x r
  obtain ⟨A,B⟩ := axes p' q' u
  by_cases e : ∃ y, (M.sub y M.omega ∨ y = blank M) ∧ x = stamp i y
  · obtain ⟨y,hy,rfl⟩ := e
    rw [mark_axis t.symm q hy]
    apply A; rw [← a,← mark_shape i p]
    exact (in_shape _ _).2.2.2 _ r
  rw [mark_off i p (fun z h g => e ⟨z,h,g⟩)]
  apply B; rw [← b,← mark_shape j q]; exact (in_shape _ _).2.2.2 _ r

theorem axes_equal (p : Tuple M n.v w) (q : Tuple M n.v v) (p' : Tuple M n.v w') (q' : Tuple M n.v v')
    (t : i ≠ j) (u : k ≠ l) (a : shape M n.v w = shape M n.v w') (b : shape M n.v v = shape M n.v v') :
    IU311Internal.EqualShape M (plus n n).v (cat n n (marked i n.v w) (marked j n.v v))
      (cat n n (marked k n.v w') (marked l n.v v')) :=
  (cat_equal _ _ _ _ _ _).mpr (subeq (axis_sub p q p' q' t u a b)
    (axis_sub p' q' p q u t a.symm b.symm))

end CE321.Bridge

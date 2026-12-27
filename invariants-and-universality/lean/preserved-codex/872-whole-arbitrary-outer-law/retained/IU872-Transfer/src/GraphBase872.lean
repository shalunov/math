import Set872

/-!
For S in a structure, the metatheory sees the subtype of members of S.
All quantification over subsets and maps must carry a code in the structure.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)


def Rep (S : V) (p : M.El S → Prop) (A : V) : Prop :=
  M.Sub A S ∧ ∀ x : M.El S, M.E x.val A ↔ p x

def Internal (S : V) (p : M.El S → Prop) : Prop :=
  ∃ A, M.Rep S p A

def MapRep (S D : V) (f : M.El S → M.El D) (g : V) : Prop :=
  M.IsFun g S D ∧ ∀ x : M.El S, M.App g x.val (f x).val

def MapInternal (S D : V) (f : M.El S → M.El D) : Prop :=
  ∃ g, M.MapRep S D f g


variable {M} {S D g : V} {f : M.El S → M.El D}

/-- Read a functional graph. This metatheoretic choice merely evaluates
the unique value of an already supplied set, pointwise. -/
noncomputable def IsFun.eval (h : M.IsFun g S D) (x : M.El S) : M.El D :=
  ⟨(h.2 x.val x.property).choose, (h.2 x.val x.property).choose_spec.1⟩

theorem IsFun.rep (h : M.IsFun g S D) : M.MapRep S D h.eval g :=
  ⟨h, fun x => (h.2 x.val x.property).choose_spec.2.1⟩

theorem MapRep.iff_app (h : M.MapRep S D f g) (x : M.El S) (y : M.El D) :
    M.App g x.val y.val ↔ y = f x := by
  constructor
  · intro hy
    obtain ⟨_, _, _, uniq⟩ := h.1.2 x.val x.property
    exact Subtype.ext ((uniq _ hy).trans (uniq _ (h.2 x)).symm)
  · rintro rfl
    exact h.2 x

theorem Cover.onto (h : M.Cover g S D) (y : M.El D) : ∃ x, h.1.eval x = y := by
  obtain ⟨x, hx, ha⟩ := h.2 _ y.property
  exact ⟨⟨x,hx⟩, ((h.1.rep.iff_app ⟨x,hx⟩ y).mp ha).symm⟩

theorem Rep.unique {p : M.El S → Prop} {A B : V} (h : M.Rep S p A)
    (h' : M.Rep S p B) (Z : M.Model) : A = B := by
  apply Z.ext
  intro z
  constructor
  · intro hz
    let x : M.El S := ⟨z, h.1 _ hz⟩
    exact (h'.2 x).mpr ((h.2 x).mp hz)
  · intro hz
    let x : M.El S := ⟨z, h'.1 _ hz⟩
    exact (h.2 x).mpr ((h'.2 x).mp hz)

end IU872.ZF.Ops

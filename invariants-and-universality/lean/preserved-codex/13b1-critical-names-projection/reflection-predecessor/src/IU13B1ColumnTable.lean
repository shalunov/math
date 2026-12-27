import IU13B1ColumnSquare

/-! Construct the four final lists from the original earlier enumerations,
an arbitrary set, and an arbitrary fixed assignment of section codes. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M E F : ZFCModel.{u}}

/-- B lists the earlier real domains in the final model. The sets of values
increase. The enumerations need not be injective or agree on their indices. -/
def increasing (g : Inclusion M F) (B : F.obj) :=
  ∀ b c, M.mem b c → M.mem c M.omegaTwo → ∀ i, M.mem i M.omegaOne →
    ∃ k, M.mem k M.omegaOne ∧ row F B (g.j c) (g.j k) = row F B (g.j b) (g.j i)

def earlier (g : Inclusion M F) (B : F.obj) (a : M.obj) (j : Inclusion E F) :=
  ∀ x, E.mem x (E.power E.omega) →
    ∃ b i, M.mem b a ∧ M.mem i M.omegaOne ∧ row F B (g.j b) (g.j i) = j.j x

structure Table (g : Inclusion M F) (B A C X Y K U : F.obj) : Prop where
  left : output F (g.j M.omegaTwo) (g.j M.omegaOne) F.omega X
  right : output F (g.j M.omegaTwo) (g.j M.omegaOne) F.omega Y
  labels : output F (g.j M.omegaTwo) (g.j M.omegaOne) F.omega K
  flags : output F (g.j M.omegaTwo) (g.j M.omegaOne) F.omega U
  square : ∀ b, M.mem b M.omegaTwo → ∀ i k, M.mem i M.omegaOne → M.mem k M.omegaOne →
    ∃ l, M.mem l M.omegaOne ∧ row F X (g.j b) (g.j l) = row F B (g.j b) (g.j i) ∧
      row F Y (g.j b) (g.j l) = row F B (g.j b) (g.j k)
  code : ∀ b i, F.mem b (g.j M.omegaTwo) → F.mem i (g.j M.omegaOne) →
    F.atPair C (row F X b i) (row F K b i)
  truth : ∀ b i, F.mem b (g.j M.omegaTwo) → F.mem i (g.j M.omegaOne) →
    (F.mem F.empty (row F U b i) ↔ F.atPair A (row F X b i) (row F Y b i))

variable {B C X Y K U : F.obj} {a : M.obj}

theorem make_table (g : Inclusion M F) (A : F.obj)
    (hB : output F (g.j M.omegaTwo) (g.j M.omegaOne) F.omega B)
    (hC : F.Map C (F.power F.omega) (F.power F.omega)) :
    ∃ X Y K U, Table g B A C X Y K U := by
  obtain ⟨f,r,hf,hr,p⟩ := square_indices M
  obtain ⟨X,hX,t⟩ := rows_at_image g hB hf
  obtain ⟨Y,hY,v⟩ := rows_at_image g hB hr
  obtain ⟨K,hK,w⟩ := make_codes hX hY hC
  obtain ⟨U,hU,q⟩ := make_truth A hX hY
  refine ⟨X,Y,K,U,hX,hY,hK,hU,?_,w,q⟩
  intro b hb i k hi hk
  obtain ⟨l,hl,rfl,rfl⟩ := p i k hi hk
  exact ⟨l,hl,t b l hb hl,v b l hb hl⟩

/-- Choose one earlier index for both arguments. -/
theorem together_earlier {g : Inclusion M F} {j : Inclusion E F}
    (ha : M.mem a M.omegaTwo) (inc : increasing g B) (old : earlier g B a j)
    (x y) (hx : E.mem x (E.power E.omega)) (hy : E.mem y (E.power E.omega)) :
    ∃ b i k, M.mem b a ∧ M.mem i M.omegaOne ∧ M.mem k M.omegaOne ∧
      row F B (g.j b) (g.j i) = j.j x ∧ row F B (g.j b) (g.j k) = j.j y := by
  obtain ⟨b,i,hb,hi,p⟩ := old x hx
  obtain ⟨c,k,hc,hk,q⟩ := old y hy
  have o := M.laws.omegaTwo_spec.1.1
  rcases (ord_mem o ha).2.2 _ _ hb hc with u|u|u
  · subst c
    exact ⟨b,i,k,hb,hi,hk,p,q⟩
  · obtain ⟨l,hl,t⟩ := inc b c u (o.1 _ ha _ hc) _ hi
    exact ⟨c,l,k,hc,hl,hk,t.trans p,q⟩
  · obtain ⟨l,hl,t⟩ := inc c b u (o.1 _ ha _ hb) _ hk
    exact ⟨b,i,l,hb,hi,hl,p,t.trans q⟩

end IU16410.ZFCModel.Columns13B1

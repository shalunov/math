import IU4101FiniteBasis
import IU4101ChartLift

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
noncomputable section
namespace IU4101SignedBasis
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Exactly one code for each old positive test and one for its
    complement relative to the unchanged raw carrier. -/
def signed (B x : M.obj) (k : N M) :=
  if hi k = 0 then IU4102.row B (lo k).v x else ¬ IU4102.row B (lo k).v x

def positiveCode (i : N M) := cp i (0 : N M)
def negativeCode (i : N M) := cp i (1 : N M)

theorem pos_spec (B x : M.obj) (i : N M) :
    signed B x (positiveCode i) ↔ IU4102.row B i.v x := by
  simp [signed,positiveCode]
theorem neg_spec (B x : M.obj) (i : N M) :
    signed B x (negativeCode i) ↔ ¬ IU4102.row B i.v x := by
  have e : (1 : N M) ≠ 0 := sn (0 : N M)
  simp [signed,negativeCode,e]

private theorem row_code {B k x : Γ → M.obj} (db : V A B) (dk : V A k) (dx : V A x) :
    D A (fun a => IU4102.row (B a) (k a) (x a)) := by
  apply D.congr (q:=fun a => IU4102.row (B a) (k a) (x a)) (p:=fun a =>
    ∃ U, M.atPair (B a) (k a) U ∧ M.mem (x a) U)
  · apply D.ex
    exact (((dk.up).ord (V.last A)).mem db.up).and (dx.up.mem (V.last A))
  · intro a
    unfold IU4102.row
    exact exists_congr fun U => and_congr_left' (val_iff (B a) (k a) U).symm

theorem signed_code {B x : Γ → M.obj} (dB : V A B) (dx : V A x)
    {k : Γ → N M} (dk : Num A k) : D A (fun a => signed (B a) (x a) (k a)) := by
  let e := dk.hi.eq (Num.const 0)
  let r := row_code dB dk.lo.v dx
  exact (e.iff r).congr (fun a => by unfold signed; by_cases h : hi (k a) = 0 <;> simp [h])

private def cylinder (X B : M.obj) (k : N M) :=
  pick M.empty (fun U => ∀ x, M.mem x U ↔ M.mem x X ∧ signed B x k)

theorem cylinder_spec (X B : M.obj) (k : N M) (x : M.obj) :
    M.mem x (cylinder X B k) ↔ M.mem x X ∧ signed B x k := by
  obtain ⟨U,e⟩ := sep X (signed_code (V.const B) (V.root M) (Num.const k))
  have h : cylinder X B k = U := pick_spec e (fun Z hZ => M.ext _ _ fun x => (hZ x).trans (e x).symm)
  rw [h,e]

theorem cylinder_code {X B : Γ → M.obj} (dX : V A X) (dB : V A B)
    {k : Γ → N M} (dk : Num A k) : V A (fun a => cylinder (X a) (B a) (k a)) := by
  apply V.pick (r:=fun a U => ∀ x, M.mem x U ↔ M.mem x (X a) ∧ signed (B a) x (k a)) (V.const M.empty)
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.last A).up).iff ((x.mem dX.up.up).and (signed_code dB.up.up x dk.up.up))

/-- Supply the missing negative mask tests without replacing the
    original raw carrier or assuming that its old tests were a basis. -/
theorem actual_signed_basis {X B : M.obj} (b : IU4101.Basic M.omega X B) :
    ∃ C, IU4101.Basic M.omega X C ∧
      (∀ k : N M, ∀ x, IU4102.row C k.v x ↔ M.mem x X ∧ signed B x k) ∧
      ∀ i : N M, ∀ x,
        (IU4102.row C (positiveCode i).v x ↔ IU4102.row B i.v x) ∧
        (IU4102.row C (negativeCode i).v x ↔ M.mem x X ∧ ¬ IU4102.row B i.v x) := by
  obtain ⟨C,gC,eC⟩ := graph_exact M.omega (P:=fun U => IU4102.sub U X)
    (cylinder_code (V.const X) (V.const B) (Num.norm (V.root M)))
    (fun i _ x hx => ((cylinder_spec X B (asN M i) x).mp hx).1)
  have rowC (k : N M) (x : M.obj) : IU4102.row C k.v x ↔ M.mem x X ∧ signed B x k := by
    unfold IU4102.row
    simp only [eC,k.ok,true_and,asN_v,exists_eq_left]
    exact cylinder_spec X B k x
  have e (i : N M) (x : M.obj) :
      (IU4102.row C (positiveCode i).v x ↔ IU4102.row B i.v x) ∧
      (IU4102.row C (negativeCode i).v x ↔ M.mem x X ∧ ¬ IU4102.row B i.v x) := by
    rw [rowC,rowC,pos_spec,neg_spec]
    exact ⟨and_iff_right_of_imp (fun h => by
      obtain ⟨U,iu,xU⟩ := h
      exact (IU4103.typed b.1 iu).2 x xU),Iff.rfl⟩
  refine ⟨C,⟨gC,?_,?_⟩,rowC,e⟩
  · intro x hx
    obtain ⟨i,hi,ix⟩ := b.2.1 x hx
    let j : N M := ⟨i,hi⟩
    exact ⟨(positiveCode j).v,(positiveCode j).ok,(e j x).1.mpr ix⟩
  · intro x y hx hy h
    apply b.2.2 x y hx hy
    intro i hi
    let j : N M := ⟨i,hi⟩
    exact (e j x).1.symm.trans ((h _ (positiveCode j).ok).trans (e j y).1)

/-- A genuine internally finite signed-cylinder refinement. The
    successor zero-mask constraints are negative singleton words;
    arbitrary finite mixtures are one represented intersection. -/
theorem actual_signed_finite_basis {X B : M.obj} (b : IU4101.Basic M.omega X B) :
    ∃ C S, IU4101.Basic M.omega X C ∧ IU4101.Basic M.omega X S ∧
      (∀ k : N M, ∀ x, IU4102.row C k.v x ↔ M.mem x X ∧ signed B x k) ∧
      (∀ w : N M, ∀ x, IU4102.row S w.v x ↔ M.mem x X ∧ IU4101FiniteBasis.AllTests C x w) ∧
      (∀ i : N M, ∀ x,
        (IU4102.row S (IU4101FiniteBasis.singleWord (positiveCode i)).v x ↔ IU4102.row B i.v x) ∧
        (IU4102.row S (IU4101FiniteBasis.singleWord (negativeCode i)).v x ↔ M.mem x X ∧ ¬ IU4102.row B i.v x)) ∧
      ∀ u v : N M, ∀ x, IU4102.row S (IU4101FiniteBasis.joinWord u v).v x ↔
        IU4102.row S u.v x ∧ IU4102.row S v.v x := by
  obtain ⟨C,c,rc,e⟩ := actual_signed_basis b
  obtain ⟨S,s,rs,ss,_,andS⟩ := IU4101FiniteBasis.finite_basic_laws c
  exact ⟨C,S,c,s,rc,rs,fun i x => ⟨(ss _ _).trans (e i x).1,(ss _ _).trans (e i x).2⟩,andS⟩

end IU4101SignedBasis

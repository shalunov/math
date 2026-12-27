import NTNStay

/-! Equal-size sibling and child rosters. The child roster pairs each
central choice with a disjoint family of margin choices as in (8.17).
The sibling roster spends the unused digit on full-word refinements. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Sizes
open Window Symbolic

variable (S : Sizes) (h : (2*S.K)^2 = S.B)
abbrev Row := S.Key × S.Key × S.Key
abbrev Second := S.Key × S.Key
def q (z : S.Row) : S.Second := (z.1,z.2.1)
def tag : S.Second ≃ Fin S.B :=
  (prodCongr finProdFinEquiv finProdFinEquiv).trans (finProdFinEquiv.trans
    (finCongr (by rw [← sq];exact h)))
def core (z : S.Row) := S.tag h (z.2.1,z.2.1)
def edgeTag (z : S.Row) := S.tag h z.2

variable (p : ℕ)
def birth (z : S.Row) := S.weave p z.1 (S.core h z) (S.edgeTag h z)
def sibling (z : S.Row) := S.stay p z.1 (S.edgeTag h z)

def common (child : Bool) (z : S.Row) (i : S.pos p) : S.Letter :=
  if child then S.birth h p z i else
    S.sibling h p z (i.cast (congrArg (S.J * ·) (S.equalWidth p).symm))

theorem common_flat (child : Bool) (z : S.Row) : Flat (S.common h p child z) := by
  cases child
  · exact (S.stay_flat p z.1 (S.edgeTag h z)).reindex
      (finCongr (congrArg (S.J * ·) (S.equalWidth p).symm))
  · exact S.weave_flat p _ _ _

theorem inherited_skew (child : Bool) (z w : S.Row) (hw : w.1 = S.flipKey z.1)
    (i : S.pos p) :
    (S.common h p child w i).1 = S.flip (S.common h p child z i.rev).1 := by
  cases child
  · let e := congrArg (S.J * ·) (S.equalWidth p).symm
    change (S.stay p w.1 (S.edgeTag h w) (i.cast e)).1 =
      S.flip (S.stay p z.1 (S.edgeTag h z) (i.rev.cast e)).1
    rw [hw,Fin.cast_rev]
    exact S.stay_skew _ _ _ _
  · change (S.weave p w.1 _ _ i).1 = S.flip (S.weave p z.1 _ _ i.rev).1
    rw [hw];exact S.weave_skew _ _ _ _ _ _

variable {p}

theorem product_iff (hp : 2 ≤ p) (child : Bool) (z w : S.Row) :
    S.productEqual (S.common h p child z) (S.common h p child w) ↔ z.1 = w.1 := by
  cases child
  · let e := finCongr (congrArg (S.J * ·) (S.equalWidth p).symm)
    have hh := S.stay_product (by omega : 0 < p) z.1 w.1 (S.edgeTag h z) (S.edgeTag h w)
    refine Iff.trans ?_ hh
    exact ⟨fun he i => by obtain ⟨j,rfl⟩ := e.surjective i;exact he j,fun he i => he (e i)⟩
  · exact S.weave_product hp _ _ _ _ _ _

theorem birth_iff (hp : 2 ≤ p) (z w : S.Row) :
    (∀ i, central p S.J (S.J*width p S.L) i.val →
      S.common h p true z i = S.common h p true w i) ↔ S.q z = S.q w := by
  have he := S.weave_birth hp z.1 w.1 (S.core h z) (S.edgeTag h z) (S.core h w) (S.edgeTag h w)
  refine he.trans ?_
  simp [q,core]

theorem row_injective (hp : 2 ≤ p) (child : Bool) : Injective (S.common h p child) := by
  intro z w he
  have ha := (S.product_iff h hp child z w).mp (by rw [he];exact fun _ => rfl)
  apply Prod.ext ha
  apply (S.tag h).injective
  cases child
  · have hh : S.sibling h p z = S.sibling h p w := by
      funext i
      obtain ⟨j,rfl⟩ := (finCongr (congrArg (S.J * ·) (S.equalWidth p).symm)).surjective i
      exact congrFun he j
    exact ((S.stay_exact (by omega : 0 < p) _ _ _ _).mp hh).2
  · exact ((S.weave_exact hp _ _ _ _ _ _).mp he).2.2

theorem key_count : Fintype.card S.Key = 2*S.K := by simp [Key]
theorem row_count : Fintype.card S.Row = (2*S.K)^3 := by
  simp only [Row,Fintype.card_prod,Fintype.card_fin,Key];ring

theorem key_surj : Surjective (fun z : S.Row => z.1) := fun a => ⟨(a,a,a),rfl⟩
theorem q_surj : Surjective S.q := fun a => ⟨(a.1,a.2,a.2),rfl⟩

theorem first_count (hp : 2 ≤ p) (child : Bool) :
    (Set.range (fun z : S.Row => fun i => (S.common h p child z i).1)).ncard = 2*S.K := by
  let f := fun a : S.Key => fun i => (S.common h p child (a,a,a) i).1
  have hf : Injective f := fun a b he =>
    (S.product_iff h hp child (a,a,a) (b,b,b)).mp (congrFun he)
  have hr : Set.range (fun z : S.Row => fun i => (S.common h p child z i).1) =
      Set.range f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.1,funext ((S.product_iff h hp child (z.1,z.1,z.1) z).mpr rfl)⟩
    · rintro ⟨a,rfl⟩;exact ⟨(a,a,a),rfl⟩
  rw [hr,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,key_count]

theorem split_count (hp : 2 ≤ p) (z : S.Row) :
    {c : S.Second | ∃ w, S.productEqual (S.common h p true z) (S.common h p true w) ∧
        S.q w = c}.ncard = 2*S.K := by
  let f := fun x : S.Key => (z.1,x)
  have hh : {c : S.Second | ∃ w, S.productEqual (S.common h p true z) (S.common h p true w) ∧
        S.q w = c} = Set.range f := by
    ext c
    constructor
    · rintro ⟨w,h₁,rfl⟩
      exact ⟨w.2.1,Prod.ext ((S.product_iff h hp true z w).mp h₁) rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(z.1,x,x),(S.product_iff h hp true _ _).mpr rfl,rfl⟩
  have hf : Injective f := fun _ _ he => (Prod.mk.inj he).2
  rw [hh,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,key_count]

theorem inner_count (hp : 2 ≤ p) (z : S.Row) :
    {w : S.Row | ∀ i, central p S.J (S.J*width p S.L) i.val →
      S.common h p true w i = S.common h p true z i}.ncard = 2*S.K := by
  let f := fun x : S.Key => (z.1,z.2.1,x)
  have hh : {w : S.Row | ∀ i, central p S.J (S.J*width p S.L) i.val →
      S.common h p true w i = S.common h p true z i} = Set.range f := by
    ext w
    simp only [Set.mem_ofPred_eq,S.birth_iff h hp]
    constructor
    · intro hw
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hw
      exact ⟨w.2.2,Prod.ext h₁.symm (Prod.ext h₂.symm rfl)⟩
    · rintro ⟨x,rfl⟩;rfl
  have hf : Injective f := fun _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2
  rw [hh,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,key_count]

end ToralAbC.Nested.Sizes

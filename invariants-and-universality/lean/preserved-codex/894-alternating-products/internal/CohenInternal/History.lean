import CohenInternal.Edges
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

def cut (T : M.obj) (i : N M) := read M T i.v

def StandardForm (n : N M) (T : M.obj) :=
  ∀ z, M.mem z T ↔ ∃ i, i ≤ n ∧ z = M.ordered i.v (cut T i)

def Walk (a x : M.obj) (n : N M) (T : M.obj) :=
  StandardForm n T ∧ cut T 0 = a ∧ cut T n = x ∧
    ∀ i, i < n → cut T (S i) ≠ a ∧ Edge (M:=M) a (cut T (S i)) (cut T i)

theorem cutD (t : V C F) (u : Num C I) : V C (fun γ => cut (F γ) (I γ)) :=
  t.rd u.v

theorem standardD (b : Num C I) (t : V C F) : D C (fun v => StandardForm (I v) (F v)) := by
  apply D.all
  apply D.iff ((V.last C).mem t.up)
  apply D.exN
  let i := Num.norm (V.last C.up)
  exact (i.le b.up.up).and ((V.last C).up.eq (i.v.ord (cutD t.up.up i)))

theorem walkD (a : V C F) (x : V C H₀) (n : Num C I) (t : V C K) :
    D C (fun v => Walk (F v) (H₀ v) (I v) (K v)) := by
  apply D.and (standardD n t)
  apply D.and ((cutD t (Num.const 0)).eq a)
  apply D.and ((cutD t n).eq x)
  apply D.allN
  let i := Num.norm (V.last C)
  let y := cutD t.up i.s
  exact (i.lt n.up).imp ((y.eq a.up).neg.and (edgeD a.up y (cutD t.up i)))

/-- The induction parameter counts peeled letters from the final degree.
The induction predicate has a pure membership definition, hence the result
also applies when the two lengths are nonstandard. -/
theorem peel (p : Walk a₀ x₀ n T) (q : Walk a₀ x₀ m U₀) (d : N M) :
    ∀ i j, plus i d = n → plus j d = m → cut T i = cut U₀ j := by
  let P (k : N M) := ∀ i j, plus i k = n → plus j k = m → cut T i = cut U₀ j
  apply D.ind (r:=P) _ _ _ d
  · apply D.allN
    apply D.allN
    let k := (Num.norm (V.root M)).up.up
    let i := (Num.norm (V.last (base M))).up
    let j := Num.norm (V.last (base M).up)
    exact ((i.add k).eq (Num.const _)).imp (((j.add k).eq (Num.const _)).imp
      ((cutD (V.const _) i).eq (cutD (V.const _) j)))
  · intro i j h t
    rw [p0] at h t
    subst i; subst j
    exact p.2.2.1.trans q.2.2.1.symm
  intro k h i j u v
  have a := h (S i) (S j) (by rw [sp,← ps,u]) (by rw [sp,← ps,v])
  have li : i < n := by rw [← u,ps]; exact ltS.mpr (leP _ _)
  have lj : j < m := by rw [← v,ps]; exact ltS.mpr (leP _ _)
  have b := (p.2.2.2 i li).2
  rw [a] at b
  exact edge_unique b (q.2.2.2 j lj).2

theorem walk_length_le (p : Walk a₀ x₀ n T) (q : Walk a₀ x₀ m U₀) : m ≤ n := by
  apply (total m n).resolve_right
  intro h
  obtain ⟨i,e⟩ := apart (Sle.mpr h)
  have v : plus (S i) n = m := by rw [sp,comm,← sp,← e]
  have z := peel p q n 0 (S i) (zp n) v
  have t : i < m := tll (next _) (by rw [← v];exact leP _ _)
  exact (q.2.2.2 i t).1 (z.symm.trans p.2.1)

theorem walk_unique (p : Walk a₀ x₀ n T) (q : Walk a₀ x₀ m U₀) : n = m ∧ T = U₀ := by
  obtain rfl := anti (walk_length_le q p) (walk_length_le p q)
  refine ⟨rfl,M.ext _ _ fun z => ?_⟩
  rw [p.1,q.1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro l
  obtain ⟨d,u⟩ := apart l
  rw [peel p q d i i u.symm u.symm]

end CohenWords.Internal

module
public import Query12
@[expose] public section
noncomputable section
open Set Module Matrix
namespace EAC.ResultI.Count.HP.Path.Relative

variable {n k r : ℕ} {U : Set (Point n)} {o : Point n}

def diff (U : Set (Point n)) (o : Point n) (i : Fin n) (p : U) :=
  p.val.1 i - o.1 i

def directions (U : Set (Point n)) (o : Point n) :=
  Submodule.span ℤ (range (diff U o))

def width (U : Set (Point n)) (o : Point n) := finrank ℤ (directions U o)

theorem row_eval {m : ℕ} (u : Fin m → (U → ℂ)) (a : Row m) (p : U) :
    (∑ i, a i • u i) p = lin a (fun i => u i p) := by
  simp [lin,Finset.sum_apply,zsmul_eq_mul]

structure Split (U : Set (Point n)) (o : Point n) (S : Rows r n) (D : Rows n r) : Prop where
  back : ∀ p ∈ U, addMap D (addMap S (p.1-o.1)) = p.1-o.1
  independent : ∀ a : Row r, (∀ p ∈ U, lin a (addMap S (p.1-o.1)) = 0) → a = 0

/-- Choose integral quotient coordinates after specialization. The origin is an
    actual point on the component. No bound on accidental constant rows is used. -/
theorem split (U : Set (Point n)) (o : Point n) :
    ∃ (S : Rows (width U o) n) (D : Rows n (width U o)), Split U o S D := by
  classical
  let N := directions U o
  let g := diff U o
  let _ : Module.Finite ℤ N := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range g))
  let B := Module.finBasis ℤ N
  let v (i : Fin n) : N := ⟨g i,Submodule.subset_span (mem_range_self i)⟩
  have h (i : Fin (finrank ℤ N)) : ∃ a : Row n, ∑ j, a j • g j = (B i).val :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (B i).property
  choose S hs using h
  let D : Rows n (finrank ℤ N) := fun i j => B.repr (v i) j
  have e (p : U) (i : Fin (finrank ℤ N)) :
      addMap S (p.val.1-o.1) i = (B i).val p := by
    rw [← hs,row_eval]
    rfl
  have ev (a : Row (finrank ℤ N)) (p : U) :
      lin a (addMap S (p.val.1-o.1)) = (∑ i, a i • B i : N).val p := by
    have he := map_sum N.subtype (fun i => a i • B i) Finset.univ
    simp only [map_smul] at he
    change _ = N.subtype (∑ i, a i • B i) p
    rw [he]
    change _ = (∑ i, a i • fun x : U => (B i).val x) p
    exact (congrArg (lin a) (funext (e p))).trans (row_eval (fun i => (B i).val) a p).symm
  refine ⟨S,D,?_,?_⟩
  · intro p hp
    funext i
    exact (ev (D i) ⟨p,hp⟩).trans (congrArg (fun w : N => w.val ⟨p,hp⟩) (B.sum_repr (v i)))
  intro a ha
  apply funext
  apply Fintype.linearIndependent_iff.mp B.linearIndependent a
  exact Subtype.ext (funext fun p => (ev a p).symm.trans (ha p.val p.property))

theorem map_sub_vec (S : Rows r n) (x y : Vec n) :
    addMap S (x-y) = addMap S x - addMap S y := by
  funext i
  simp [addMap,lin,mul_sub,Finset.sum_sub_distrib]

variable {S : Rows r n} {D : Rows n r} {A : Rows k n}

theorem Split.vanish (h : Split U o S D) (M : Rows k r)
    (hz : ∀ p ∈ U, addMap M (addMap S (p.1-o.1)) = 0) : M = 0 :=
  funext fun i => h.independent (M i) fun p hp => congrFun (hz p hp) i

theorem Split.identity (h : Split U o S D) : S*D = 1 := by
  apply sub_eq_zero.mp
  apply h.vanish
  intro p hp
  have e (B C : Rows r r) (x : Vec r) : addMap (B-C) x = addMap B x - addMap C x := by
    funext i
    simp [addMap,lin,sub_mul,Finset.sum_sub_distrib]
  rw [e,add_comp,h.back p hp,EAC.add_one,sub_self]

theorem Split.kernel (h : Split U o S D) (ho : o ∈ U) {u : Vec k}
    (ha : ∀ p ∈ U, addMap A p.1 = u) : A*D = 0 := by
  apply h.vanish
  intro p hp
  rw [add_comp,h.back p hp,map_sub_vec,ha p hp,ha o ho,sub_self]

theorem Split.dim_le (h : Split U o S D) (hs : Sat A) (he : A*D = 0) : r ≤ n-k := by
  have hz (x : Row r) : D.mulVecLin x ∈ LinearMap.ker A.mulVecLin := by
    change (A.mulVecLin.comp D.mulVecLin) x = 0
    rw [← Matrix.mulVecLin_mul,he]
    simp
  let g := D.mulVecLin.codRestrict (LinearMap.ker A.mulVecLin) hz
  have hi : Function.Injective g := by
    intro x y eq
    have eq' : (S.mulVecLin.comp D.mulVecLin) x = (S.mulVecLin.comp D.mulVecLin) y :=
      congrArg S.mulVecLin (congrArg Subtype.val eq)
    rwa [← Matrix.mulVecLin_mul,h.identity,Matrix.mulVecLin_one] at eq'
  have hl := LinearMap.finrank_le_finrank_of_injective (f := g) hi
  have ht := A.mulVecLin.finrank_range_add_finrank_ker
  have surj : Function.Surjective A.mulVecLin :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr hs
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at ht
  simp only [finrank_pi,Fintype.card_fin] at hl ht
  omega

end EAC.ResultI.Count.HP.Path.Relative
end

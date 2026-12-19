module
public import Lattice12
@[expose] public section
noncomputable section
open Set Matrix
namespace EAC.ResultI.Count.HP.Path.Relative

variable {n k r : ℕ} {U : Set (Point n)} {o : Point n}
  {S : Rows r n} {D : Rows n r}

/-- All frozen additive rows impose their matching exponential values.
    The reverse character test is needed only in quotient rank at least two. -/
def Frozen (U : Set (Point n)) (o : Point n) :=
  ∀ a : Row n, (∀ p ∈ U, lin a p.1 = lin a o.1) →
    ∀ p ∈ U, chi a p.2 = Complex.exp (lin a o.1)

def NoExtra (U : Set (Point n)) (o : Point n) :=
  ∀ (a : Row n) (c : ℂ), (∀ p ∈ U, chi a p.2 = c) →
    ∀ p ∈ U, lin a p.1 = lin a o.1

def offset (S : Rows r n) (D : Rows n r) (o : Point n) :=
  addMap (1-D*S) o.1

theorem Split.pos (h : Split U o S D) (hd : AddDim U 1) : 0 < r := by
  by_contra hn
  obtain rfl : r = 0 := by omega
  have he (p : Point n) (hp : p ∈ U) : p.1 = o.1 := by
    have e := (h.back p hp).symm
    apply sub_eq_zero.mp
    rw [e]
    funext i
    simp [addMap,lin]
  obtain ⟨i,hi⟩ := hd.1
  let c := o.1 (i 0)
  have H := hi _ ((Poly.x (0 : Fin 1)).sub (Poly.c c)) (fun p hp => by
    change p.1 (i 0) - c = 0
    rw [he p hp]
    exact sub_self _) (fun _ => c+1)
  change c+1-c = 0 at H
  simp at H

theorem Split.base (h : Split U o S D) {p : Point n} (hp : p ∈ U) :
    addMap (1-D*S) p.1 = offset S D o := by
  apply sub_eq_zero.mp
  rw [offset,← map_sub_vec]
  have e (x : Vec n) : addMap (1-D*S) x = addMap 1 x - addMap (D*S) x := by
    funext i
    simp [addMap,lin,Matrix.one_apply,sub_mul,Finset.sum_sub_distrib]
  rw [e,EAC.add_one,add_comp,h.back p hp,sub_self]

theorem Split.inverse (h : Split U o S D) (hc : ClosedG U) (hf : Frozen U o)
    (p : Point n) (hp : p ∈ U) :
    restore D (offset S D o) (pairMap S p) = p := by
  have e : monMap (1-D*S) p.2 = expo (offset S D o) := by
    funext i
    exact hf ((1-D*S : Rows n n) i) (fun y hy => congrFun (h.base hy) i) p hp
  have he : (1-D*S)+D*S = 1 := sub_add_cancel 1 _
  apply Prod.ext
  · change offset S D o + addMap D (addMap S p.1) = p.1
    rw [← h.base hp,← add_comp]
    have add (B C : Rows n n) : addMap B p.1 + addMap C p.1 = addMap (B+C) p.1 := by
      funext i
      simp [addMap,lin,add_mul,Finset.sum_add_distrib]
    rw [add,he,EAC.add_one]
  change expo (offset S D o) * monMap D (monMap S p.2) = p.2
  rw [← e,← mon_comp D S (hc.1 p hp),← mon_plus _ _ (hc.1 p hp),he,mon_one]

theorem Split.moves (h : Split U o S D) (ho : o ∈ U) {a : Row r} (ha : a ≠ 0) (c : ℂ) :
    ∃ p ∈ U, lin a (addMap S p.1) ≠ c := by
  by_contra! e
  apply ha
  apply h.independent
  intro p hp
  rw [map_sub_vec]
  have l (x y : Vec r) : lin a (x-y) = lin a x - lin a y := by
    simp [lin,mul_sub,Finset.sum_sub_distrib]
  rw [l,e p hp,e o ho,sub_self]

theorem Split.free (h : Split U o S D) (ho : o ∈ U) (hc : ClosedG U) (hn : NoExtra U o) :
    Free (imageClosure U S) := by
  intro a ha c
  obtain ⟨p,hp,hp'⟩ := h.moves ho ha c
  refine ⟨⟨_,map_into hc S hp,hp'⟩,?_⟩
  by_contra! e
  let B : Rows 1 r := fun _ => a
  have eq (p : Point n) (hp : p ∈ U) : chi ((B*S) 0) p.2 = c :=
    (congrFun (mon_comp B S (hc.1 p hp)) 0).trans (e _ (map_into hc S hp))
  obtain ⟨x,hx,hx'⟩ := h.moves ho ha (lin ((B*S) 0) o.1)
  exact hx' ((congrFun (add_comp B S x.1) 0).symm.trans (hn _ c eq x hx))
end EAC.ResultI.Count.HP.Path.Relative
end

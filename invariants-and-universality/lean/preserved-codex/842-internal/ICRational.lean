import ICProduct

/-! Internal rational comparisons, rounded cuts and sums, expressed using
the recursively characterized operations on the model's natural numbers. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n p q r s t u : V}

def ratioLt (w a b c d : V) :=
  ∃ m n, nprod w a d m ∧ nprod w c b n ∧ e m n
def sumBound (z w a b i j m : V) :=
  ∃ k p q r, nprod w a m k ∧ nprod w i b p ∧ nprod w j b q ∧ nsum z w p q r ∧ e k r
def rounded (z w r : V) :=
  rel r (N w) (fun b => N w b ∧ b ≠ z) ∧
  (∃ a b, rat z w a b ∧ ¬ G r a b) ∧
  (∀ a b c d, rat z w a b → G r c d → ratioLt w a b c d → G r a b) ∧
  (∀ a b, G r a b → ∃ c d, G r c d ∧ ratioLt w a b c d)
def cutSum (z w x y r : V) :=
  rounded z w r ∧ ∀ a b, rat z w a b →
    (G r a b ↔ G x a b ∨ G y a b ∨
      ∃ i j m, G x i m ∧ G y j m ∧ sumBound z w a b i j m)

namespace ZF
variable (h : ZF z w)
include h

theorem cross (na : N w a) (nb : N w b) (nc : N w c) (nd : N w d) :
    ltSize (box a d) (box c b) ↔ ratioLt w a b c d := by
  constructor
  · intro lt
    obtain ⟨p,hp,_⟩ := h.prodExists na nd
    obtain ⟨q,hq,_⟩ := h.prodExists nc nb
    exact ⟨p,q,hp,hq,(h.sizeOrder (h.namedBox _ _) (h.namedBox _ _) hp hq).mp lt⟩
  · rintro ⟨p,q,hp,hq,lt⟩
    exact (h.sizeOrder (h.namedBox _ _) (h.namedBox _ _) hp hq).mpr lt

theorem taggedCross (na : N w a) (nb : N w b) (ni : N w i) (nj : N w j) (nm : N w m) :
    ltSize (box a m) (joinTag z w (box i b) (box j b)) ↔ sumBound z w a b i j m := by
  have l := h.namedBox a m
  have u := h.namedBox i b
  have v := h.namedBox j b
  have r := h.namedTag u v
  constructor
  · intro lt
    obtain ⟨k,pk,_⟩ := h.prodExists na nm
    obtain ⟨p,pp,_⟩ := h.prodExists ni nb
    obtain ⟨q,pq,_⟩ := h.prodExists nj nb
    obtain ⟨s,ps,_⟩ := h.sumExists pp.1 pq.1
    exact ⟨k,p,q,s,pk,pp,pq,ps,(h.sizeOrder l r pk (h.sizeTag u v pp pq ps)).mp lt⟩
  · rintro ⟨k,p,q,s,pk,pp,pq,ps,lt⟩
    exact (h.sizeOrder l r pk (h.sizeTag u v pp pq ps)).mpr lt

theorem cut_iff_rounded : cut z w r ↔ rounded z w r := by
  constructor
  · rintro ⟨rr,bd,c⟩
    refine ⟨rr,bd,?_,?_⟩
    · intro a b i j ab ij lt
      obtain ⟨ni,nj,_⟩ := rr.typed ij
      exact (c a b ab).mpr ⟨i,j,ij,(h.cross ab.1 ab.2.1 ni nj).mpr lt⟩
    · intro a b ab
      have ra : rat z w a b := rr.typed ab
      obtain ⟨i,j,ij,lt⟩ := (c a b ra).mp ab
      obtain ⟨ni,nj,_⟩ := rr.typed ij
      exact ⟨i,j,ij,(h.cross ra.1 ra.2.1 ni nj).mp lt⟩
  · rintro ⟨rr,bd,lower,round⟩
    refine ⟨rr,bd,?_⟩
    intro a b ra
    constructor
    · intro ab
      obtain ⟨i,j,ij,lt⟩ := round _ _ ab
      obtain ⟨ni,nj,_⟩ := rr.typed ij
      exact ⟨i,j,ij,(h.cross ra.1 ra.2.1 ni nj).mpr lt⟩
    · rintro ⟨i,j,ij,lt⟩
      obtain ⟨ni,nj,_⟩ := rr.typed ij
      exact lower _ _ _ _ ra ij ((h.cross ra.1 ra.2.1 ni nj).mp lt)

theorem zeroCut : cut z w z := by
  obtain ⟨i,ni,si⟩ := h.next h.zero
  have iz := h.neZero ((si _).mpr (.inr rfl))
  exact h.cut_iff_rounded.mpr ⟨fun _ a => (h.empty _ a).elim,
    ⟨z,i,⟨h.zero,ni,iz⟩,h.noEmptyEntry _ _⟩,fun _ _ _ _ _ t => (h.noEmptyEntry _ _ t).elim,
    fun _ _ t => (h.noEmptyEntry _ _ t).elim⟩

theorem plus_iff_cutSum (cx : cut z w x) (cy : cut z w y) :
    plus z w x y r ↔ cutSum z w x y r := by
  have hx {a b i j m : V} (ab : rat z w a b) (im : G x i m) (jm : G y j m) :=
    h.taggedCross ab.1 ab.2.1 (cx.1.typed im).1 (cy.1.typed jm).1 (cx.1.typed im).2.1
  constructor
  · rintro ⟨cr,pr⟩
    refine ⟨h.cut_iff_rounded.mp cr,fun a b ab => (pr _ _ ab).trans ?_⟩
    apply or_congr_right
    apply or_congr_right
    exact ⟨fun ⟨i,j,m,im,jm,lt⟩ => ⟨i,j,m,im,jm,(hx ab im jm).mp lt⟩,
      fun ⟨i,j,m,im,jm,lt⟩ => ⟨i,j,m,im,jm,(hx ab im jm).mpr lt⟩⟩
  · rintro ⟨cr,pr⟩
    refine ⟨h.cut_iff_rounded.mpr cr,fun a b ab => (pr _ _ ab).trans ?_⟩
    apply or_congr_right
    apply or_congr_right
    exact ⟨fun ⟨i,j,m,im,jm,lt⟩ => ⟨i,j,m,im,jm,(hx ab im jm).mpr lt⟩,
      fun ⟨i,j,m,im,jm,lt⟩ => ⟨i,j,m,im,jm,(hx ab im jm).mp lt⟩⟩
end ZF
end IU842

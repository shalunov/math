import ICChoice
import ICSeries

/-! Full alternating histories. The player to move is recorded first in the
pair. The second player has seen one more opposing move. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {l i j k m n f g p t r s : V}
def lag (z l i j : V) := (l = z ∧ i = j) ∨ (l ≠ z ∧ succ i j)
def stage (z w l p : V) :=
  ∃ i j a b, N w i ∧ lag z l i j ∧ seq w i a ∧ seq w j b ∧ op a b p
def atMove (z w l t x y i : V) :=
  ∃ j a b p v, lag z l i j ∧ seq w i a ∧ sub a x ∧ seq w j b ∧ sub b y ∧
    op a b p ∧ G t p v ∧ G x i v
def legal (z w l t x y n : V) := ∀ i, e i n → atMove z w l t x y i
def fullAD (z w : V) :=
  ∀ A : V, rel A (play w) (play w) →
    (∃ t, fn t (stage z w z) (N w) ∧ ∀ x y, play w x → play w y →
      legal z w z t x y w → G A x y) ∨
    (∃ t, fn t (stage z w w) (N w) ∧ ∀ x y, play w x → play w y →
      legal z w w t y x w → ¬ G A x y)
def watches (z w l t x y : V) :=
  ∀ i, N w i → ∃ j a v, lag z l i j ∧ seq w j a ∧ sub a y ∧ G t a v ∧ G x i v

theorem G.liftSub (s : sub f g) (r : G f a b) : G g a b := by
  obtain ⟨p,hp,o⟩ := r
  exact ⟨p,s p hp,o⟩

theorem fn.dom {P Q R : V → Prop} (hf : fn f P Q) (hp : ∀ x, R x ↔ P x) :
    fn f R Q := by
  have : R = P := funext fun x => propext (hp x)
  exact this.symm ▸ hf

namespace ZF
variable (h : ZF z w)
include h

theorem wne : w ≠ z := h.neZero h.zero

theorem lagNat (ni : N w i) (a : lag z l i j) : N w j :=
  a.elim (fun h' => h'.2 ▸ ni) (fun h' => h.nextMem ni h'.2)

theorem lagUnique (a : lag z l i j) (b : lag z l i k) : j = k := by
  rcases a with ⟨rfl,rfl⟩|⟨hl,sj⟩
  · exact (b.resolve_right fun t => t.1 rfl).2
  · exact h.uniqueSucc sj (b.resolve_left fun t => hl t.1).2

theorem lagBack (a : lag z l i j) (b : lag z l k j) : i = k := by
  rcases a with ⟨rfl,rfl⟩|⟨hl,sj⟩
  · exact (b.resolve_right fun t => t.1 rfl).2.symm
  have sk := (b.resolve_left fun t => hl t.1).2
  by_contra ne
  have ki := ((sj k).mp ((sk _).mpr (.inr rfl))).resolve_right (Ne.symm ne)
  have ik := ((sk i).mp ((sj _).mpr (.inr rfl))).resolve_right ne
  obtain ⟨p,hp⟩ := h.pair i k
  obtain ⟨x,hx,hmin⟩ := h.regular (h.neZero ((hp i).mpr (.inl rfl)))
  rcases (hp _).mp hx with rfl|rfl
  · exact hmin _ ki ((hp _).mpr (.inr rfl))
  · exact hmin _ ik ((hp _).mpr (.inl rfl))

theorem seqLen (s : seq w i a) (t : seq w j a) : i = j := by
  apply h.ext
  exact fun x => ⟨fun hx => (fn.typed t (fn.val s hx).choose_spec).1,
    fun hx => (fn.typed s (fn.val t hx).choose_spec).1⟩

theorem seqBetween (s : seq w i a) (t : seq w j b) (u : seq w k c)
    (ac : sub a c) (bc : sub b c) (ij : sub i j) : sub a b := by
  apply h.relSub s.1
  intro x y xy
  obtain ⟨v,xv⟩ := fn.val t (ij _ (fn.typed s xy).1)
  have xc := xy.liftSub ac
  exact fn.unique u (xv.liftSub bc) xc (fn.typed u xc).1 ▸ xv

theorem seqSame (s : seq w i a) (t : seq w i b) (u : seq w k c)
    (ac : sub a c) (bc : sub b c) : a = b :=
  h.antisymm (h.seqBetween s t u ac bc (.refl _)) (h.seqBetween t s u bc ac (.refl _))

theorem historySet : ∃ H, ∀ x, e x H ↔ hist w x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p,hp⟩ := h.product w w
  obtain ⟨s,hs⟩ := h.pow p
  obtain ⟨H,hH⟩ := h.sep s (hist w) (by fm)
  refine ⟨H,fun x => (hH x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,nn,px⟩
  apply (hs x).mpr
  intro a ha
  obtain ⟨i,j,hi,hj,o⟩ := px.1 _ ha
  exact (hp a).mpr ⟨i,j,h.natSub nn _ hi,hj,o⟩

theorem stageSet (l : V) : ∃ H, ∀ x, e x H ↔ stage z w l x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,hB⟩ := h.historySet
  obtain ⟨p,hp⟩ := h.product B B
  obtain ⟨H,hH⟩ := h.sep p (stage z w l) (by fm)
  refine ⟨H,fun x => (hH x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,a,b,ni,u,sa,sb,o⟩
  exact (hp x).mpr ⟨a,b,(hB a).mpr ⟨i,ni,sa⟩,(hB b).mpr ⟨j,h.lagNat ni u,sb⟩,o⟩

theorem legalUnique (ft : fn t (stage z w l) (N w))
    (nm : N w m) (ax : seq w m a) (bx : seq w m b) (py : seq w n y)
    (la : legal z w l t a y m) (lb : legal z w l t b y m) : a = b := by
  have : Nonempty V := ⟨z⟩
  let fail := fun i => e i m ∧ ∃ v, G a i v ∧ ¬ G b i v
  apply h.fnExt ax bx
  intro i v iv
  by_contra bad
  have im := (fn.typed ax iv).1
  obtain ⟨k,nk,⟨km,c,kc,bc⟩,first⟩ := h.subsetLeast fail (by fm)
    ⟨i,h.natSub nm i im,im,v,iv,bad⟩
  obtain ⟨j,x,u,p,r,lag1,px,xa,pu,uy,o,pr,kr⟩ := la k km
  obtain ⟨j',x',u',p',r',lag2,px',xb,pu',uy',o',pr',kr'⟩ := lb k km
  have xy : sub x b := by
    apply h.relSub px.1
    intro i d id
    have ia := id.liftSub xa
    by_contra no
    exact first i (fn.typed px id).1 ⟨(fn.typed ax ia).1,d,ia,no⟩
  have ex := h.seqSame px px' bx xy xb
  subst x'
  have ej := h.lagUnique lag1 lag2
  subst j'
  have eu := h.seqSame pu pu' py uy uy'
  subst u'
  have ep := h.opSingle o o'
  subst p'
  have hh := (ft.typed pr).1
  have rr := ft.unique pr pr' hh
  subst r'
  exact bc (fn.unique ax kr kc km ▸ kr')
end ZF
end IU842

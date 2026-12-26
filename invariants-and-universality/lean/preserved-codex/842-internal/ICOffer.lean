import ICGameRules
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C : V}

def quoteQ {z w : V} {h : ZF z w} (g : V) (r : Q h) (i : V) :=
  link g r.n.val r.d.val i

def offerCode {z w : V} {h : ZF z w} (g : V) (r s : Q h) (i : V) :=
  ∃ a b, quoteQ g r a ∧ quoteQ g s b ∧ link g a b i

def rawOffer (z w g i a b c d : V) :=
  rat z w a b ∧ rat z w c d ∧ ∃ u v, link g a b u ∧ link g c d v ∧ link g u v i

def responseOK (z w g i j : V) :=
  ∃ a b c d, rawOffer z w g i a b c d ∧ ((j = z ∧ a ≠ z) ∨ (j ≠ z ∧ c ≠ z))

def pending (z w g p q x y n a b : V) :=
  (n = z ∧ a = p ∧ b = q) ∨
  ∃ k i j r s t u, succ k n ∧ G x k i ∧ G y k j ∧ rawOffer z w g i r s t u ∧
    ((j = z ∧ a = r ∧ b = s) ∨ (j ≠ z ∧ a = t ∧ b = u))

def moves (z w g B : V) := ∀ i j, N w i → N w j → (G B i j ↔ responseOK z w g i j)

namespace ZF
variable (h : ZF z w)
include h

theorem quoteExists (ig : inj g (box w w) (N w)) (r : Q h) :
    ∃ i, quoteQ g r i := h.linkExists ig r.n.nat r.d.nat

theorem offerExists (ig : inj g (box w w) (N w)) (r s : Q h) :
    ∃ i, offerCode g r s i := by
  obtain ⟨a,qa⟩ := h.quoteExists ig r
  obtain ⟨b,qb⟩ := h.quoteExists ig s
  obtain ⟨i,ic⟩ := h.linkExists ig (linkNat ig qa) (linkNat ig qb)
  exact ⟨i,a,b,qa,qb,ic⟩

theorem offerNat (ig : inj g (box w w) (N w)) {r s : Q h} (oc : offerCode g r s i) :
    N w i := by
  obtain ⟨_,_,_,_,t⟩ := oc
  exact linkNat ig t

theorem offerUnique (ig : inj g (box w w) (N w)) {r s : Q h}
    (oc : offerCode g r s i) (od : offerCode g r s j) : i = j := by
  obtain ⟨a,b,qa,qb,ab⟩ := oc
  obtain ⟨u,v,qu,qv,uv⟩ := od
  rw [h.linkUnique ig qu qa,h.linkUnique ig qv qb] at uv
  exact h.linkUnique ig ab uv

omit h in
theorem rawUnique (ig : inj g (box w w) (N w)) {a' b' c' d' : V}
    (oc : rawOffer z w g i a b c d) (od : rawOffer z w g i a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨_,_,x,y,ax,by',xy⟩ := oc
  obtain ⟨_,_,u,v,au,bv,uv⟩ := od
  obtain ⟨xu,yv⟩ := linkInjective ig xy uv
  subst u; subst v
  obtain ⟨ea,eb⟩ := linkInjective ig ax au
  exact ⟨ea,eb,linkInjective ig by' bv⟩

theorem responseTable (g : V) : ∃ B, moves z w g B := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,_,pB⟩ := h.relSet w w (responseOK z w g) (by fm)
  exact ⟨B,fun i j ni nj => (pB _ _).trans
    ⟨fun t => t.2.2,fun t => ⟨ni,nj,t⟩⟩⟩

theorem replySpec (ig : inj g (box w w) (N w)) (mb : moves z w g B)
    {r s : Q h} (oc : offerCode g r s i) (nj : N w j) :
    G B i j ↔ ((j = z ∧ 0 < r) ∨ (j ≠ z ∧ 0 < s)) := by
  rw [mb _ _ (h.offerNat ig oc) nj,Q.positive,Q.positive]
  have raw : rawOffer z w g i r.n.val r.d.val s.n.val s.d.val :=
    ⟨r.ratOf,s.ratOf,oc⟩
  constructor
  · rintro ⟨a,b,c,d,code,ok⟩
    obtain ⟨ea,_,ec,_⟩ := rawUnique ig code raw
    subst a; subst c
    exact ok.imp (fun t => ⟨t.1,(h.zeroLe r.n.nat).resolve_right t.2⟩)
      (fun t => ⟨t.1,(h.zeroLe s.n.nat).resolve_right t.2⟩)
  · exact fun ok => ⟨_,_,_,_,raw,ok.imp
      (fun t => ⟨t.1,NN.ne_zero t.2⟩) (fun t => ⟨t.1,NN.ne_zero t.2⟩)⟩

theorem pendingUnique (ig : inj g (box w w) (N w)) (px : seq w n x) (py : seq w n y)
    (pa : pending z w g p q x y n a b) (pc : pending z w g p q x y n c d) :
    a = c ∧ b = d := by
  rcases pa with ⟨nz,rfl,rfl⟩|⟨k,i,j,r,s,t,u,sk,ki,kj,raw,o⟩ <;>
    rcases pc with ⟨nz',ec,ed⟩|⟨k',i',j',r',s',t',u',sk',ki',kj',raw',o'⟩
  · exact ⟨ec.symm,ed.symm⟩
  · exact (h.neZero ((sk' _).mpr (.inr rfl)) nz).elim
  · exact (h.neZero ((sk _).mpr (.inr rfl)) nz').elim
  · have eq := h.lagBack (l := w) (i := k) (j := n) (k := k')
      (.inr ⟨h.wne,sk⟩) (.inr ⟨h.wne,sk'⟩)
    subst k'
    have kn := (sk _).mpr (.inr rfl)
    have ei := fn.unique px ki ki' kn
    have ej := fn.unique py kj kj' kn
    subst i'; subst j'
    obtain ⟨er,es,et,eu⟩ := rawUnique ig raw raw'
    subst r'; subst s'; subst t'; subst u'
    rcases o with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;>
      rcases o' with ⟨h4,h5,h6⟩|⟨h4,h5,h6⟩
    · exact ⟨h2.trans h5.symm,h3.trans h6.symm⟩
    · exact (h4 h1).elim
    · exact (h1 h4).elim
    · exact ⟨h2.trans h5.symm,h3.trans h6.symm⟩
end ZF
end IU842

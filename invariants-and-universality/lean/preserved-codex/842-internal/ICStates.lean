import ICFirst

/-! Natural codes of states used to unfold a responding strategy. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H : V}

def state (g H s x y a b : V) := ∃ i j k l,
  G H x i ∧ G H y j ∧ link g i j k ∧ link g a b l ∧ link g k l s
def reserve (g H s a b : V) := ∃ x y, state g H s x y a b
def insideSum (z w r a b c d : V) :=
  ∃ u v t s, nprod w a d u ∧ nprod w c b v ∧ nsum z w u v s ∧
    nprod w b d t ∧ G r s t
def secured (z w C m g p q U B T n x y a b : V) :=
  N w n ∧ seq w n x ∧ seq w n y ∧ clean w U B x y n ∧ followII w T x y n ∧
  rat z w a b ∧ a ≠ z ∧
  ∃ c d, pending z w g p q x y n c d ∧ rat z w c d ∧
    ∀ v t r, bitMatch z n y v → cyl C n v t → G m t r → insideSum z w r c d a b
def registered (z w C m g H p q U B T D : V) :=
  ∀ s, e s D ↔ N w s ∧ ∃ n x y a b,
    state g H s x y a b ∧ secured z w C m g p q U B T n x y a b

structure Codec (w g H : V) : Prop where
  gi : inj g (box w w) (N w)
  hi : inj H (hist w) (N w)

namespace ZF
variable (h : ZF z w)
include h

theorem stateExists (co : Codec w g H) (hx : hist w x) (hy : hist w y) (a : Q h) :
    ∃ s, state g H s x y a.n.val a.d.val := by
  obtain ⟨i,xi⟩ := co.hi.1.val hx
  obtain ⟨j,yj⟩ := co.hi.1.val hy
  obtain ⟨k,ijk⟩ := h.linkExists co.gi (co.hi.1.typed xi).2 (co.hi.1.typed yj).2
  obtain ⟨l,abl⟩ := h.quoteExists co.gi a
  obtain ⟨s,kls⟩ := h.linkExists co.gi (linkNat co.gi ijk) (linkNat co.gi abl)
  exact ⟨s,i,j,k,l,xi,yj,ijk,abl,kls⟩

omit h in
theorem stateNat (co : Codec w g H) (st : state g H s x y a b) : N w s := by
  obtain ⟨_,_,_,_,_,_,_,_,m⟩ := st
  exact linkNat co.gi m

omit h in
theorem decode (co : Codec w g H) (u : state g H s x y a b) (v : state g H s p q c d) :
    x = p ∧ y = q ∧ a = c ∧ b = d := by
  obtain ⟨i,j,k,l,xi,yj,ijk,abl,m⟩ := u
  obtain ⟨i',j',k',l',pi,qj,ijk',cdl,m'⟩ := v
  obtain ⟨kk,ll⟩ := linkInjective co.gi m' m
  subst k'; subst l'
  obtain ⟨ii,jj⟩ := linkInjective co.gi ijk' ijk
  subst i'; subst j'
  exact ⟨co.hi.2 _ _ _ xi pi,co.hi.2 _ _ _ yj qj,linkInjective co.gi abl cdl⟩

theorem inside_iff (r : V) (a b : Q h) :
    insideSum z w r a.n.val a.d.val b.n.val b.d.val ↔ (a+b).below r := by
  constructor
  · rintro ⟨u,v,t,s,pu,pv,ps,pt,st⟩
    rw [h.prodUnique pu (NN.mul a.n b.d),h.prodUnique pv (NN.mul b.n a.d)] at ps
    rw [h.sumUnique ps (NN.add _ _),h.prodUnique pt (NN.mul a.d b.d)] at st
    exact st
  · exact fun e => ⟨_,_,_,_,NN.mul a.n b.d,NN.mul b.n a.d,
      NN.add (a.n*b.d) (b.n*a.d),NN.mul a.d b.d,e⟩

theorem registry (C m g H p q U B T : V) : ∃ D, registered z w C m g H p q U B T D := by
  have : Nonempty V := ⟨z⟩
  exact h.sep w (fun s => ∃ n x y a b, state g H s x y a b ∧
    secured z w C m g p q U B T n x y a b) (by fm)

theorem initialState (co : Codec w g H) (rules : Rules z w C m g U B p q)
    (reg : registered z w C m g H p q U B T D)
    (a : Q h) (pa : 0 < a)
    (fit : ∀ r, G m C r → (Q.ofRat h rules.stake + a).below r) :
    ∃ s, e s D ∧ state g H s z z a.n.val a.d.val := by
  have e0 := (h.emptySeq z).1
  obtain ⟨s,st⟩ := h.stateExists co ⟨z,h.zero,e0⟩ ⟨z,h.zero,e0⟩ a
  refine ⟨s,(reg s).mpr ⟨stateNat co st,z,z,z,_,_,st,h.zero,e0,e0,
    fun _ e => (h.empty _ e).elim,fun _ e => (h.empty _ e).elim,
    a.ratOf,NN.ne_zero ((Q.positive _).mp pa),p,q,.inl ⟨rfl,rfl,rfl⟩,rules.stake,?_⟩,st⟩
  intro v t r _ ct tr
  rw [h.cylUnique ct (h.cylEmpty C v)] at tr
  exact (h.inside_iff r (Q.ofRat h rules.stake) a).mpr (fit r tr)

theorem matchesSome (y n : V) : ∃ x, bitMatch z n y x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨x,hx⟩ := h.sep n (fun i => ∃ b, G y i b ∧ b ≠ z) (by fm)
  exact ⟨x,fun i ni => (hx i).trans (and_iff_right ni)⟩

theorem matchMass {a b t u : V} (lm : law z w (bor w C) m)
    (ma : bitMatch z n y a) (mb : bitMatch z n y b)
    (ca : cyl C n a t) (cb : cyl C n b u) (tr : G m t p) (ur : G m u q) : p = q := by
  have ab := matchesAgree ma mb
  have eq : t = u := h.ext fun i => by
    rw [ca,cb]
    exact and_congr_right fun _ => ⟨ab.symm.trans,ab.trans⟩
  subst u
  exact lm.1.unique tr ur (lm.1.typed ur).1
end ZF
end IU842

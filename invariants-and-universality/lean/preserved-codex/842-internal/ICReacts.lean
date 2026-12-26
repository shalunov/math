import ICStates

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H : V}

def reacts (w T x n j i b : V) := ∃ y, seq w j y ∧ sub x y ∧ G y n i ∧ G T y b
def goesLeft {z w : V} {h : ZF z w} (g T x n j : V) (a b : Q h) :=
  ∃ i, offerCode g a b i ∧ reacts w T x n j i z

def passes (z w g H D l s t : V) :=
  e t D ∧ ∃ x y a b u v c d n j r,
    state g H s x y a b ∧ state g H t u v c d ∧ seq w n x ∧ seq w j u ∧
    succ n j ∧ sub x u ∧ sub y v ∧ G v n r ∧ (r = z ↔ l = z)

namespace ZF
variable (h : ZF z w)
include h

theorem reactExists (ft : fn T (hist w) (N w)) (nn : N w n)
    (px : seq w n x) (nj : succ n j) (ni : N w i) :
    ∃ b, reacts w T x n j i b := by
  obtain ⟨u,⟨pu,xu,ui⟩,_⟩ := h.append px nj ni
  obtain ⟨b,ub⟩ := ft.val (x := u) ⟨j,h.nextMem nn nj,pu⟩
  exact ⟨b,u,pu,xu,ui,ub⟩

theorem leftIff (ig : inj g (box w w) (N w)) (ft : fn T (hist w) (N w))
    (px : seq w n x) (nj : succ n j) {a b : Q h}
    (o : offerCode g a b i) (r : reacts w T x n j i t) :
    goesLeft g T x n j a b ↔ t = z := by
  refine ⟨?_,fun e => ⟨i,o,e ▸ r⟩⟩
  rintro ⟨k,ok,u,pu,xu,uk,uz⟩
  obtain ⟨v,pv,xv,vi,vt⟩ := r
  have ki := h.offerUnique ig ok o
  subst k
  have eq := (h.append px nj (h.offerNat ig o)).unique ⟨pu,xu,uk⟩ ⟨pv,xv,vi⟩
  subst v
  exact ft.unique vt uz (ft.typed vt).1

theorem gridReacts (g T x n j : V) (m : NN h) (hm : 0 < m) :
    ∃ R, ∀ a b, NN.chooseL R a b ↔ goesLeft g T x n j (Q.grid hm a) (Q.grid hm b) := by
  have : Nonempty V := ⟨z⟩
  let P := fun a b => ∃ i, (∃ u v, link g a m.val u ∧ link g b m.val v ∧ link g u v i) ∧
    reacts w T x n j i z
  obtain ⟨R,_,sR⟩ := h.relSet w w P (by fm)
  exact ⟨R,fun a b => (sR a.val b.val).trans
    ⟨fun t => t.2.2,fun t => ⟨a.nat,b.nat,t⟩⟩⟩

theorem responseLaw (rules : Rules z w C m g U B p q) (win : secondWins z w U B A T)
    (nn : N w n) (px : seq w n x) (py : seq w n y) (nj : succ n j)
    (cl : clean w U B x y n) (fl : followII w T x y n) (pr : prices z w C m y n u v)
    {r : Q h} (pend : pending z w g p q x y n r.n.val r.d.val)
    (a b : Q h) (pay : pays u v r a b) :
    (goesLeft g T x n j a b → 0 < a) ∧ (¬goesLeft g T x n j a b → 0 < b) := by
  obtain ⟨i,o⟩ := h.offerExists rules.ig a b
  obtain ⟨t,react⟩ := h.reactExists win.1 nn px nj (h.offerNat rules.ig o)
  have iff' := h.leftIff rules.ig win.1 px nj o react
  obtain ⟨l,pl,xl,li,lt⟩ := react
  have ok := (h.bidSpec rules.ig rules.lm rules.table nn px py pr (r := r) pend o).mpr pay
  have it := h.secondLegal win nn nj px py cl fl pl xl li ok lt
  have sel := (h.replySpec rules.ig rules.moves o (win.1.typed lt).2).mp it
  rw [iff']
  exact ⟨fun tz => (sel.resolve_right fun u => u.1 tz).2,
    fun tz => (sel.resolve_left fun u => tz u.1).2⟩
end ZF
end IU842

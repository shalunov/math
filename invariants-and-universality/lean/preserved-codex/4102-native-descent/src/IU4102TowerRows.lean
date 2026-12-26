import IU4102FunctionalRecursion
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def binaryF (b : Nat) : F := alt (voidF b) (ex (both (voidF 0) (succF 0 (b+1))))
theorem binaryS (s : Nat → V) (b : Nat) :
    sat (binaryF b) s ↔ void (s b) ∨ ∃ z : V, void z ∧ succ z (s b) := by
  simp only [binaryF,orS,voidS,exS,andS,succS,push]

def totalF (f x : Nat) : F :=
  ex (.all (iffF (valF (f+2) (x+2) 0) (.eq 0 1)))

theorem totalS (s : Nat → V) (f x : Nat) :
    sat (totalF f x) s ↔ ∃ y, ∀ z, val (s f) (s x) z ↔ z = y := by
  simp only [totalF,exS,iffS,valS,sat,push]

def binaryGraphF (w f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (.mem 1 (w+3)) (both (binaryF 0) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (f+1) 0)))

theorem binaryGraphS (s : Nat → V) (w f : Nat) :
    sat (binaryGraphF w f) s ↔ graph (s f) (el (s w))
      (fun b => void b ∨ ∃ z : V, void z ∧ succ z b) := by
  simp only [binaryGraphF,graph,el,sat,andS,exS,binaryS,pairS,totalS,push]

def succGraphF (w C j f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (.mem 1 (w+3)) (both (rowF (C+3) (j+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (f+1) 0)))

theorem succGraphS (s : Nat → V) (w C j f : Nat) :
    sat (succGraphF w C j f) s ↔ graph (s f) (el (s w)) (row (s C) (s j)) := by
  simp only [succGraphF,graph,el,sat,andS,exS,rowS,pairS,totalS,push]

def ladderDomainF (L i k : Nat) : F := ex (relF (L+1) (i+1) (k+1) 0)
theorem ladderDomainS (s : Nat → V) (L i k : Nat) :
    sat (ladderDomainF L i k) s ↔ LadderDomain (s L) (s i) (s k) := by
  simp only [ladderDomainF,LadderDomain,exS,relS,push]

def limitGraphF (L C i f : Nat) : F :=
  both (both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (ladderDomainF (L+3) (i+3) 1) (pairF 2 1 0))))))
    (.all (.imp (ladderDomainF (L+1) (i+1) 0) (totalF (f+1) 0))))
    (.all (.all (.all (.imp (relF (L+3) (i+3) 2 1)
      (.imp (valF (f+3) 2 0) (rowF (C+3) 1 0))))))

theorem limitGraphS (s : Nat → V) (L C i f : Nat) :
    sat (limitGraphF L C i f) s ↔ LimitCode (s L) (s C) (s i) (s f) := by
  simp only [limitGraphF,LimitCode,fam,graph,sat,andS,exS,ladderDomainS,pairS,totalS,relS,valS,rowS,push,true_and]

def codeF (w L C i x : Nat) : F :=
  alt (both (voidF i) (binaryGraphF w x))
    (alt (ex (both (succF 0 (i+1)) (succGraphF (w+1) (C+1) 0 (x+1))))
      (both (limF i) (limitGraphF L C i x)))

theorem codeS (s : Nat → V) (w L C i x : Nat) :
    sat (codeF w L C i x) s ↔ code (s w) (s L) (s C) (s i) (s x) := by
  simp only [codeF,code,LimitCode,orS,andS,exS,voidS,binaryGraphS,succS,succGraphS,limS,limitGraphS,push]
  rfl

def hitF (E j x y : Nat) : F :=
  .all (.all (.imp (valF (x+2) 1 0)
    (ex (ex (both (valF (y+4) 1 0) (relF (E+4) (j+4) 2 0))))))

theorem hitS (s : Nat → V) (E j x y : Nat) :
    sat (hitF E j x y) s ↔ hit (s E) (s j) (s x) (s y) := by
  simp only [hitF,hit,sat,valS,exS,andS,relS,push]

def sameF (L E i x y : Nat) : F :=
  alt (both (voidF i) (.eq x y))
    (alt (ex (both (succF 0 (i+1)) (both (hitF (E+1) 0 (x+1) (y+1))
      (hitF (E+1) 0 (y+1) (x+1)))))
      (both (limF i) (.all (.all (.all (.all (.imp (relF (L+4) (i+4) 3 2)
        (.imp (valF (x+4) 3 1) (.imp (valF (y+4) 3 0) (relF (E+4) 2 1 0))))))))))

theorem sameS (s : Nat → V) (L E i x y : Nat) :
    sat (sameF L E i x y) s ↔ same (s L) (s E) (s i) (s x) (s y) := by
  simp only [sameF,same,orS,andS,voidS,sat,exS,succS,hitS,limS,relS,valS,push]

/-- Formula-defined extensional sets of all literal codes at a stage. -/
def CodeSet (w L C i D : V) : Prop := ∀ x, x ∈ D ↔ code w L C i x
def codeSetF (w L C i D : Nat) : F :=
  .all (iffF (.mem 0 (D+1)) (codeF (w+1) (L+1) (C+1) (i+1) 0))

theorem codeSetS (s : Nat → V) (w L C i D : Nat) :
    sat (codeSetF w L C i D) s ↔ CodeSet (s w) (s L) (s C) (s i) (s D) := by
  simp only [codeSetF,CodeSet,sat,iffS,codeS,push]

def RelPair (L E i D p : V) : Prop :=
  ∃ x y, x ∈ D ∧ y ∈ D ∧ pair p x y ∧ same L E i x y
def relPairF (L E i D p : Nat) : F :=
  ex (ex (both (.mem 1 (D+2)) (both (.mem 0 (D+2)) (both (pairF (p+2) 1 0)
    (sameF (L+2) (E+2) (i+2) 1 0)))))

theorem relPairS (s : Nat → V) (L E i D p : Nat) :
    sat (relPairF L E i D p) s ↔ RelPair (s L) (s E) (s i) (s D) (s p) := by
  simp only [relPairF,RelPair,exS,andS,sat,pairS,sameS,push]

def RelSet (L E i D U : V) : Prop := ∀ p, p ∈ U ↔ RelPair L E i D p
def relSetF (L E i D U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (relPairF (L+1) (E+1) (i+1) (D+1) 0))

theorem relSetS (s : Nat → V) (L E i D U : Nat) :
    sat (relSetF L E i D U) s ↔ RelSet (s L) (s E) (s i) (s D) (s U) := by
  simp only [relSetF,RelSet,sat,iffS,relPairS,push]

theorem relSetExists (H : ZF V) (L E i D : V) : ∃ U, RelSet L E i D U := by
  obtain ⟨B,bd⟩ := pairBound H D D
  obtain ⟨U,hu⟩ := sep H B (RelPair L E i D) (relPairF 1 2 3 4 0)
    (push L (push E (push i fun _ => D))) (by intro; simp only [relPairS,push])
  exact ⟨U,fun p => (hu p).trans (and_iff_right_of_imp fun ⟨x,y,hx,hy,k,_⟩ => bd x y p hx hy k)⟩

def QuotMember (i D U A : V) : Prop :=
  (void i ∧ void A) ∨ (¬ void i ∧ cls (el D) (val U) A)

def quotMemberF (i D U A : Nat) : F :=
  alt (both (voidF i) (voidF A)) (both (.imp (voidF i) .bot)
    (ex (both (.mem 0 (D+1)) (.all (iffF (.mem 0 (A+2))
      (both (.mem 0 (D+2)) (valF (U+2) 1 0)))))))

theorem quotMemberS (s : Nat → V) (i D U A : Nat) :
    sat (quotMemberF i D U A) s ↔ QuotMember (s i) (s D) (s U) (s A) := by
  simp only [quotMemberF,QuotMember,cls,el,orS,andS,voidS,sat,exS,iffS,valS,push,Not]

def QuotSet (i D U Q : V) : Prop := ∀ A, A ∈ Q ↔ QuotMember i D U A
def quotSetF (i D U Q : Nat) : F :=
  .all (iffF (.mem 0 (Q+1)) (quotMemberF (i+1) (D+1) (U+1) 0))

theorem quotSetS (s : Nat → V) (i D U Q : Nat) :
    sat (quotSetF i D U Q) s ↔ QuotSet (s i) (s D) (s U) (s Q) := by
  simp only [quotSetF,QuotSet,sat,iffS,quotMemberS,push]

theorem quotSetExists (H : ZF V) (i D U : V) : ∃ Q, QuotSet i D U Q := by
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 D
  obtain ⟨Q,hQ⟩ := sep H P (QuotMember i D U) (quotMemberF 1 2 3 0)
    (push i (push D fun _ => U)) (by intro; simp only [quotMemberS,push])
  refine ⟨Q,fun A => (hQ A).trans (and_iff_right_of_imp ?_)⟩
  intro h
  apply (hP A).mpr
  rcases h with ⟨_,h⟩|⟨_,_,_,h⟩
  · exact fun y hy => (h y hy).elim
  · exact fun y hy => ((h y).mp hy).1

/-- Individual C_i sets exist by bounding all graphs inside a
single power set, without selecting codes or representatives. -/
theorem codeSetExists (H : ZF V) {w a L C i : V} (hw : omega w) (lad : ladder w a L) :
    ∃ D, CodeSet w L C i D := by
  obtain ⟨z,zw,zv⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨b,hb⟩ := H.2.2.2.1 z o
  obtain ⟨R,rR⟩ := rangeSetExists H C
  have rangeBound (j x : V) (h : row C j x) :
      ∃ S, S ∈ R ∧ x ∈ S := by
    obtain ⟨S,jS,xS⟩ := h
    exact ⟨S,(((rR R).mpr rfl) S).mpr ⟨j,jS⟩,xS⟩
  obtain ⟨S,hS⟩ := H.2.2.2.2.1 R
  obtain ⟨A,hA⟩ := H.2.2.2.1 w i
  obtain ⟨B,hB⟩ := H.2.2.2.2.1 A
  obtain ⟨K,hK⟩ := H.2.2.2.1 b S
  obtain ⟨T,hT⟩ := H.2.2.2.2.1 K
  obtain ⟨U,bd⟩ := pairBound H B T
  obtain ⟨P,eP⟩ := H.2.2.2.2.2.1 U
  have inDom (j : V) (h : j ∈ w ∨ j ∈ i) : j ∈ B := by
    rcases h with h|h
    · exact (hB j).mpr ⟨w,(hA w).mpr (.inl rfl),h⟩
    · exact (hB j).mpr ⟨i,(hA i).mpr (.inr rfl),h⟩
  have fromRow (j x : V) (h : row C j x) : x ∈ T :=
    (hT x).mpr ⟨S,(hK S).mpr (.inr rfl),(hS x).mpr (rangeBound j x h)⟩
  have fromBit (x : V) (h : void x ∨ ∃ j : V, void j ∧ succ j x) : x ∈ T := by
    have eq : x = z ∨ x = o := by
      rcases h with vx|⟨j,vj,sj⟩
      · exact .inl (ext H fun k => ⟨fun h => (vx k h).elim,fun h => (zv k h).elim⟩)
      · have jz := ext H (a := j) (b := z) fun k =>
          ⟨fun h => (vj k h).elim,fun h => (zv k h).elim⟩
        exact .inr (succEq H (jz ▸ sj) so)
    exact (hT x).mpr ⟨b,(hK b).mpr (.inl rfl),(hb x).mpr eq⟩
  obtain ⟨D,hD⟩ := sep H P (code w L C i) (codeF 1 2 3 4 0)
    (push w (push L (push C fun _ => i))) (by intro; simp only [codeS,push])
  refine ⟨D,fun f => (hD f).trans (and_iff_right_of_imp ?_)⟩
  intro h
  apply (eP f).mpr
  intro p hp
  rcases h with ⟨_,g⟩|⟨j,_,g⟩|⟨_,g,v⟩
  · obtain ⟨n,y,hn,hy,k⟩ := g.1 p hp
    exact bd n y p (inDom n (.inl hn)) (fromBit y hy) k
  · obtain ⟨n,y,hn,hy,k⟩ := g.1 p hp
    exact bd n y p (inDom n (.inl hn)) (fromRow j y hy) k
  · obtain ⟨n,y,⟨j,nj⟩,_,k⟩ := g.1 p hp
    exact bd n y p (inDom n (by
      obtain ⟨f,if',nf⟩ := nj
      rcases lad.2 i f if' with l|l
      · exact .inr (typed l.1 nf).1
      · exact .inl (typed l.1 nf).1))
      (fromRow j y (v n j y nj ⟨p,hp,k⟩)) k

end IU4102.Native

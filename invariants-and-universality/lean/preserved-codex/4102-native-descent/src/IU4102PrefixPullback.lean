import IU4102ActualCrossLadders
import IU4102Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure ModelBijection (A B : V → Prop) (f : V) : Prop where
  graph : graph f A B
  inj : inj f
  onto : onto f B

theorem quotientRowBijection (H : ZF V) {w a L C E Q L' C' E' Q' i : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q') (cnt : emb (el a) (el w)) (ia : le i a) :
    ∃ f, ModelBijection (row Q i) (row Q' i) f := by
  obtain ⟨⟨f,gf,if'⟩,⟨g,gg,ig⟩⟩ := actualCrossLadderRows H hw ha old new t t' cnt i ia
  obtain ⟨D,eD⟩ := rowSet t.2.2.1 ia
  obtain ⟨D',eD'⟩ := rowSet t'.2.2.1 ia
  have e : el D = row Q i := funext fun k => propext (eD k)
  have e' : el D' = row Q' i := funext fun k => propext (eD' k)
  have fd : maps f D D' := by
    change graph f (el D) (el D')
    rw [e,e']
    exact gf
  have gd : maps g D' D := by
    change graph g (el D') (el D)
    rw [e,e']
    exact gg
  obtain ⟨p,gp,ip,op,_⟩ := internalBernstein H fd ig gd if'
  have gp' : graph p (el D) (el D') := gp
  exact ⟨p,⟨e ▸ e' ▸ gp',ip,e' ▸ op⟩⟩

theorem invertModelBijection (H : ZF V) {A B : V → Prop} {b : V}
    (hB : internal B) (f : ModelBijection A B b) :
    ∃ g, ModelBijection B A g ∧ ∀ y x, val g y x ↔ val b x y := by
  obtain ⟨g,gg,eg⟩ := makeGraph H hB (fun y x => val b x y)
    (ex (both (pairF 1 2 0) (valF 3 0 2)))
    (fun _ => b) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ k => (typed f.graph k).1) (by
      intro y hy
      obtain ⟨x,xy⟩ := f.onto y hy
      exact ⟨x,fun z => ⟨fun zy => f.inj z x y zy xy,fun e => e.symm ▸ xy⟩⟩)
  have e (y x : V) : val g y x ↔ val b x y :=
    (eg y x).trans (and_iff_right_of_imp fun h => (typed f.graph h).2)
  refine ⟨g,⟨gg,?_,?_⟩,e⟩
  · intro x y z xz yz
    exact unique f.graph ((e x z).mp xz) ((e y z).mp yz)
  · intro x ax
    obtain ⟨y,xy⟩ := total f.graph ax
    exact ⟨y,(e y x).mpr xy⟩

def PrefixPullPair (P b i p : V) : Prop :=
  ∃ x y u v, pair p x y ∧ val b x u ∧ val b y v ∧ rel P i u v

def prefixPullPairF (P b i p : Nat) : F :=
  ex <| ex <| ex <| ex <| both (pairF (p+4) 3 2) <|
    both (valF (b+4) 3 1) (both (valF (b+4) 2 0) (relF (P+4) (i+4) 1 0))

theorem prefixPullPairS (s : Nat → V) (P b i p : Nat) :
    sat (prefixPullPairF P b i p) s ↔ PrefixPullPair (s P) (s b) (s i) (s p) := by
  simp only [prefixPullPairF,PrefixPullPair,exS,andS,pairS,valS,relS,push]

def PrefixPullRow (P b i R : V) : Prop := ∀ p, p ∈ R ↔ PrefixPullPair P b i p

def prefixPullRowF (P b i R : Nat) : F :=
  .all (iffF (.mem 0 (R+1)) (prefixPullPairF (P+1) (b+1) (i+1) 0))

theorem prefixPullRowS (s : Nat → V) (P b i R : Nat) :
    sat (prefixPullRowF P b i R) s ↔ PrefixPullRow (s P) (s b) (s i) (s R) := by
  simp only [prefixPullRowF,PrefixPullRow,sat,iffS,prefixPullPairS,push]

/-- Pull the entire raw-prefix family back along one actual
bijection of the top quotient. Transport does not choose any
representative from a fiber or change the prefix cofinal ladder. -/
theorem actualPrefixPullback (H : ZF V) {a P b : V} {A B : V → Prop}
    (gB : graph b A B) (int : internal A) :
    ∃ R, fam R (el a) ∧
      ∀ i x y, rel R i x y ↔ i ∈ a ∧ ∃ u v, val b x u ∧ val b y v ∧ rel P i u v := by
  obtain ⟨D,d⟩ := int
  obtain ⟨U,eU⟩ := pairBound H D D
  have rows (i : V) : ∃ R, PrefixPullRow P b i R := by
    obtain ⟨R,eR⟩ := sep H U (PrefixPullPair P b i) (prefixPullPairF 1 2 3 0)
      (push P (push b fun _ => i)) (by intros; simp only [prefixPullPairS,push])
    exact ⟨R,fun p => (eR p).trans (and_iff_right_of_imp fun ⟨x,y,u,v,h,xu,yv,_⟩ =>
      eU x y p ((d x).mpr (typed gB xu).1) ((d y).mpr (typed gB yv).1) h)⟩
  obtain ⟨R,gR,eR⟩ := makeGraph H ⟨a,fun _ => Iff.rfl⟩ (PrefixPullRow P b)
    (ex (both (pairF 1 2 0) (prefixPullRowF 3 4 2 0)))
    (push P fun _ => b) (by intros; simp only [exS,andS,pairS,prefixPullRowS,push])
    (fun _ _ _ _ => trivial) (by
      intro i ia
      obtain ⟨S,eS⟩ := rows i
      exact ⟨S,fun T => ⟨fun e => ext H fun p => (e p).trans (eS p).symm,fun eq => eq.symm ▸ eS⟩⟩)
  refine ⟨R,gR,?_⟩
  intro i x y
  constructor
  · rintro ⟨S,is,p,ps,pxy⟩
    obtain ⟨ia,h⟩ := (eR i S).mp is
    obtain ⟨x',y',u,v,px'y',xu,yv,uv⟩ := (h p).mp ps
    obtain ⟨e,e'⟩ := pairInj px'y' pxy
    subst x'; subst y'
    exact ⟨ia,u,v,xu,yv,uv⟩
  · rintro ⟨ia,u,v,xu,yv,uv⟩
    obtain ⟨S,is⟩ := total gR ia
    obtain ⟨p,pxy⟩ := pairExists H x y
    exact ⟨S,is,p,(((eR i S).mp is).2 p).mpr ⟨x,y,u,v,pxy,xu,yv,uv⟩,pxy⟩

theorem pulledPrefixMeet {a S P R b x y u v : V} {A B : V → Prop}
    (si : sub S a) (gB : graph b A B)
    (relaw : ∀ i x y, rel R i x y ↔ i ∈ a ∧ ∃ u v, val b x u ∧ val b y v ∧ rel P i u v)
    (xu : val b x u) (yv : val b y v) :
    meet R S x y ↔ meet P S u v := by
  constructor
  · intro h i hi
    obtain ⟨_,u',v',xu',yv',uv⟩ := (relaw i x y).mp (h i hi)
    have e := unique gB xu' xu
    have e' := unique gB yv' yv
    exact e' ▸ e ▸ uv
  · exact fun h i hi => (relaw i x y).mpr ⟨si i hi,u,v,xu,yv,h i hi⟩

end IU4102.Native

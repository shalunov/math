import IU4101Canon
import IU4101Borel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ClassRead (D K i x A : V) : Prop :=
  ∀ y, y ∈ A ↔ y ∈ D ∧ rel K i x y

def classReadF (D K i x A : Nat) : F :=
  .all (iffF (.mem 0 (A+1)) (both (.mem 0 (D+1)) (relF (K+1) (i+1) (x+1) 0)))

theorem classReadS (s : Nat → V) (D K i x A : Nat) :
    sat (classReadF D K i x A) s ↔ ClassRead (s D) (s K) (s i) (s x) (s A) := by
  simp only [classReadF, ClassRead, sat, iffS, andS, relS, push]

theorem classReadExists (H : ZF V) (D K i x : V) :
    ∃ A, ∀ B, ClassRead D K i x B ↔ B = A := by
  obtain ⟨A,h⟩ := sep H D (rel K i x) (relF 1 2 3 0) (push K (push i fun _ => x))
    (by intro; simp only [relS,push])
  exact ⟨A,fun B => ⟨fun e => ext H fun y => (e y).trans (h y).symm,fun e => e.symm ▸ h⟩⟩

/-- A pair in the pullback of the canonical i-class map along p. The
graph p identifies the raw diagram quotient with its actual target row. -/
def ReaderPair (D K p i c : V) : Prop :=
  ∃ X U, pair c X U ∧ ∃ x, val p X x ∧ ClassRead D K i x U

def readerPairF (D K p i c : Nat) : F :=
  ex (ex (both (pairF (c+2) 1 0)
    (ex (both (valF (p+3) 2 0) (classReadF (D+3) (K+3) (i+3) 0 1)))))

theorem readerPairS (s : Nat → V) (D K p i c : Nat) :
    sat (readerPairF D K p i c) s ↔ ReaderPair (s D) (s K) (s p) (s i) (s c) := by
  simp only [readerPairF, ReaderPair, exS, andS, pairS, valS, classReadS, push]

def Reader (D K p i f : V) : Prop :=
  ∀ c, c ∈ f ↔ ReaderPair D K p i c

def readerF (D K p i f : Nat) : F :=
  .all (iffF (.mem 0 (f+1)) (readerPairF (D+1) (K+1) (p+1) (i+1) 0))

theorem readerS (s : Nat → V) (D K p i f : Nat) :
    sat (readerF D K p i f) s ↔ Reader (s D) (s K) (s p) (s i) (s f) := by
  simp only [readerF, Reader, sat, iffS, readerPairS, push]

theorem readerExists (H : ZF V) {A : V → Prop} {D K p : V}
    (gp : graph p A (el D)) (i : V) : ∃ f, ∀ g, Reader D K p i g ↔ g = f := by
  let R := fun X U : V => ∃ x, val p X x ∧ ClassRead D K i x U
  obtain ⟨f,g,e⟩ := makeGraph (A := A) (B := fun _ => True) H (graphDomain H gp) R
    (ex (both (pairF 1 2 0)
      (ex (both (valF 6 3 0) (classReadF 4 5 7 0 1)))))
    (push D (push K (push p fun _ => i)))
    (by intros; simp only [exS,andS,pairS,valS,classReadS,R,push])
    (fun _ _ _ _ => trivial) (by
      intro X hX
      obtain ⟨x,hx⟩ := total gp hX
      obtain ⟨U,hU⟩ := classReadExists H D K i x
      refine ⟨U,fun T => ⟨?_,?_⟩⟩
      · rintro ⟨y,hy,hT⟩
        have eq := unique gp hy hx
        exact (hU T).mp (eq ▸ hT)
      · intro ep
        exact ⟨x,hx,(hU T).mpr ep⟩)
  have hf : Reader D K p i f := by
    intro c
    constructor
    · intro hc
      obtain ⟨X,U,_,_,q⟩ := g.1 c hc
      exact ⟨X,U,q,((e X U).mp ⟨c,hc,q⟩).2⟩
    · rintro ⟨X,U,q,x,hx,hU⟩
      obtain ⟨c',hc',q'⟩ := (e X U).mpr ⟨(typed gp hx).1,x,hx,hU⟩
      exact (pairEq H q q').symm ▸ hc'
  exact ⟨f,fun f' => ⟨fun h => ext H fun c => (h c).trans (hf c).symm,
    fun h => h.symm ▸ hf⟩⟩

theorem readFamily (H : ZF V) {A : V → Prop} {D K p θ : V}
    (gp : graph p A (el D)) :
    ∃ F, fam F (el θ) ∧ ∀ i f, val F i f ↔ i ∈ θ ∧ Reader D K p i f := by
  exact makeGraph H ⟨θ,fun _ => Iff.rfl⟩ (fun i f => Reader D K p i f)
    (ex (both (pairF 1 2 0) (readerF 3 4 5 2 0))) (push D (push K fun n =>
      match n with | 0 => p | _ => θ))
    (by intros; simp only [exS,andS,pairS,readerS,push])
    (fun _ _ _ _ => trivial) (fun i _ => readerExists H gp i)

theorem readerValue (H : ZF V) {D K p i f X U : V}
    (hf : Reader D K p i f) :
    val f X U ↔ ∃ x, val p X x ∧ ClassRead D K i x U := by
  constructor
  · rintro ⟨c,hc,q⟩
    obtain ⟨Y,T,q',h⟩ := (hf c).mp hc
    obtain ⟨rfl,rfl⟩ := pairInj q q'
    exact h
  · intro h
    obtain ⟨c,q⟩ := pairExists H X U
    exact ⟨c,(hf c).mpr ⟨X,U,q,h⟩,q⟩

theorem readerGraph (H : ZF V) {A : V → Prop} {D K p i f : V}
    (gp : graph p A (el D)) (hf : Reader D K p i f) : fam f A := by
  constructor
  · intro c hc
    obtain ⟨X,U,q,x,hx,_⟩ := (hf c).mp hc
    exact ⟨X,U,(typed gp hx).1,trivial,q⟩
  · intro X hX
    obtain ⟨x,hx⟩ := total gp hX
    obtain ⟨U,hU⟩ := classReadExists H D K i x
    refine ⟨U,fun B => (readerValue H hf).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,hy,hB⟩
      exact (hU B).mp ((unique gp hy hx) ▸ hB)
    · intro eq
      exact ⟨x,hx,(hU B).mpr eq⟩

theorem readerKernel (H : ZF V) {A : V → Prop} {D K p i f X Y x y : V}
    (gp : graph p A (el D)) (hf : Reader D K p i f) (px : val p X x) (py : val p Y y)
    (rf : ∀ z, z ∈ D → rel K i z z) (sy : ∀ z v, rel K i z v → rel K i v z)
    (tr' : ∀ z v t, rel K i z v → rel K i v t → rel K i z t) :
    kernel f X Y ↔ rel K i x y := by
  constructor
  · rintro ⟨U,hX,hY⟩
    obtain ⟨x',hx',hU⟩ := (readerValue H hf).mp hX
    obtain ⟨y',hy',hV⟩ := (readerValue H hf).mp hY
    have ex' := unique gp hx' px
    have ey' := unique gp hy' py
    subst x'
    subst y'
    have hy := (typed gp py).2
    exact ((hU y).mp ((hV y).mpr ⟨hy,rf y hy⟩)).2
  · intro h
    obtain ⟨U,hu⟩ := classReadExists H D K i x
    have hU := (hu U).mpr rfl
    have hV : ClassRead D K i y U := fun v =>
      (hU v).trans (and_congr_right fun _ =>
        ⟨tr' y x v (sy x y h),tr' x y v h⟩)
    exact ⟨U,(readerValue H hf).mpr ⟨x,px,hU⟩,(readerValue H hf).mpr ⟨y,py,hV⟩⟩

end IU4102.Native

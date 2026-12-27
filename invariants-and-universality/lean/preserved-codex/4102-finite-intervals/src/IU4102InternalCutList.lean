import IU4102ImmediateGeometry
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Pull back an arbitrary coded observer using a single model graph t
from raw inputs into raw classes. -/
def Observed (t f x y : V) : Prop :=
  ∃ A D z, val t x A ∧ val t y D ∧ val f A z ∧ val f D z

def observedF (t f x y : Nat) : F :=
  ex (ex (ex (both (valF (t+3) (x+3) 2) (both (valF (t+3) (y+3) 1)
    (both (valF (f+3) 2 0) (valF (f+3) 1 0))))))

theorem observedS (s : Nat → V) (t f x y : Nat) :
    sat (observedF t f x y) s ↔ Observed (s t) (s f) (s x) (s y) := by
  simp only [observedF,Observed,exS,andS,valS,push]

def SplitWitness (X R t f i : V) : Prop :=
  ∃ x y, x ∈ X ∧ y ∈ X ∧ meet R i x y ∧ ¬ Observed t f x y

def splitWitnessF (X R t f i : Nat) : F :=
  ex (ex (both (.mem 1 (X+2)) (both (.mem 0 (X+2)) (both (meetF (R+2) (i+2) 1 0)
    (.imp (observedF (t+2) (f+2) 1 0) .bot)))))

theorem splitWitnessS (s : Nat → V) (X R t f i : Nat) :
    sat (splitWitnessF X R t f i) s ↔ SplitWitness (s X) (s R) (s t) (s f) (s i) := by
  simp only [splitWitnessF,SplitWitness,exS,andS,meetS,observedS,sat,push,Not]

def SplitCut (a X R t f k : V) : Prop :=
  ∀ i, i ∈ k ↔ i ∈ a ∧ SplitWitness X R t f i

def splitCutF (a X R t f k : Nat) : F :=
  .all (iffF (.mem 0 (k+1)) (both (.mem 0 (a+1))
    (splitWitnessF (X+1) (R+1) (t+1) (f+1) 0)))

theorem splitCutS (s : Nat → V) (a X R t f k : Nat) :
    sat (splitCutF a X R t f k) s ↔ SplitCut (s a) (s X) (s R) (s t) (s f) (s k) := by
  simp only [splitCutF,SplitCut,sat,iffS,andS,splitWitnessS,push]

theorem SplitCut.bound (H : ZF V) {a X R t f k : V} (ha : ord a)
    (cut : SplitCut a X R t f k) : le k a := by
  have ka : sub k a := fun i ik => ((cut i).mp ik).1
  have ok : ord k := by
    refine ⟨?_,fun i ik => ha.2 i (ka i ik)⟩
    intro i ik j ji
    obtain ⟨ia,x,y,hx,hy,m,n⟩ := (cut i).mp ik
    exact (cut j).mpr ⟨ha.1 i ia j ji,x,y,hx,hy,fun l lj => m l (ha.2 i ia j ji l lj),n⟩
  exact leOfSub H ok ha ka

/-- The vector exists even before homogeneity. Each coordinate lists
all prefixes still carrying a counterexample. No family of witnesses
or representatives is selected. -/
theorem internalCutList (H : ZF V) {a X R t θ F' : V}
    (ha : ord a) (ls : fam F' (el θ)) :
    ∃ j, graph j (el θ) (fun k => le k a) ∧
      ∀ i f k, val F' i f → (val j i k ↔ SplitCut a X R t f k) := by
  have single (f : V) : ∃ k, ∀ l, SplitCut a X R t f l ↔ l = k := by
    obtain ⟨k,e⟩ := sep H a (SplitWitness X R t f) (splitWitnessF 1 2 3 4 0)
      (push X (push R (push t fun _ => f))) (by intro; simp only [splitWitnessS,push])
    exact ⟨k,fun l => ⟨fun p => ext H fun i => (p i).trans (e i).symm,fun q => q.symm ▸ e⟩⟩
  obtain ⟨j,gj,ej⟩ := makeGraph (A := el θ) (B := fun k => le k a) H ⟨θ,fun _ => Iff.rfl⟩
    (fun i k => ∃ f, val F' i f ∧ SplitCut a X R t f k)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (splitCutF 5 6 7 8 0 1)))))
    (push F' (push a (push X (push R fun _ => t))))
    (by intros; simp only [exS,andS,pairS,valS,splitCutS,push])
    (fun _ _ _ ⟨_,_,c⟩ => c.bound H ha) (by
      intro i hi
      obtain ⟨f,fi⟩ := total ls hi
      obtain ⟨k,ek⟩ := single f
      exact ⟨k,fun l => ⟨fun ⟨_,p,c⟩ => (ek l).mp ((unique ls p fi) ▸ c),
        fun e => ⟨f,fi,(ek l).mpr e⟩⟩⟩)
  exact ⟨j,gj,fun i f k p => (ej i k).trans
    ⟨fun ⟨_,_,q,c⟩ => (unique ls q p) ▸ c,fun c => ⟨(typed ls p).1,f,p,c⟩⟩⟩

end IU4102.Native

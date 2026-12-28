import IU4101FiniteRead
import IU4101SyncEval
import IU4101SyncBasis
import IU4101ChartRelativeReduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

def BasisAtoms (w P O R At : V) : Prop :=
  ∀ j p, val At j p ↔ j ∈ w ∧ p ∈ P ∧ ∀ y, val R p y → row O j y

def basisAtomsF (w P O R At : Nat) : F :=
  .all (.all (iffF (valF (At+2) 1 0) (both (.mem 1 (w+2)) (both (.mem 0 (P+2))
    (.all (.imp (valF (R+3) 1 0) (rowF (O+3) 2 0)))))))

theorem basisAtomsS (s : Nat → V) (w P O R At : Nat) :
    sat (basisAtomsF w P O R At) s ↔ BasisAtoms (s w) (s P) (s O) (s R) (s At) := by
  simp only [basisAtomsF,BasisAtoms,sat,andS,iffS,valS,rowS,push]

def Readout (w a I L W B Slots P G Y O E N R At J Z : V) : Prop :=
  (∀ p y, val R p y ↔ Extension w a I L W B Slots P Y p y) ∧
  BasisAtoms w P O R At ∧
  (∀ n p, val J n p ↔ n ∈ w ∧ p ∈ P ∧ ∃ j, val N n j ∧ val At j p) ∧
  ∀ n, n ∈ w → ∀ p, val Z n p ↔ NorTruth P G E J Z n p

def readoutF (w a I L W B Slots P G Y O E N R At J Z : Nat) : F :=
  both (.all (.all (iffF (valF (R+2) 1 0)
    (extensionF (w+2) (a+2) (I+2) (L+2) (W+2) (B+2) (Slots+2) (P+2) (Y+2) 1 0))))
    (both (basisAtomsF w P O R At) (both
      (.all (.all (iffF (valF (J+2) 1 0) (both (.mem 1 (w+2)) (both (.mem 0 (P+2))
        (ex (both (valF (N+3) 2 0) (valF (At+3) 0 1))))))))
      (.all (.imp (.mem 0 (w+1)) (.all (iffF (valF (Z+2) 1 0)
        (norTruthF (P+2) (G+2) (E+2) (J+2) (Z+2) 1 0)))))))

theorem readoutS (s : Nat → V) (w a I L W B Slots P G Y O E N R At J Z : Nat) :
    sat (readoutF w a I L W B Slots P G Y O E N R At J Z) s ↔
    Readout (s w) (s a) (s I) (s L) (s W) (s B) (s Slots) (s P) (s G) (s Y)
      (s O) (s E) (s N) (s R) (s At) (s J) (s Z) := by
  simp only [readoutF,Readout,sat,andS,iffS,valS,exS,extensionS,basisAtomsS,norTruthS,push]

variable {w a I L W B Slots P G Y O E N R At J Z : V}

theorem readout_exists (H : ZF V) (ma : IU4101.Matrix w E) (wf : IU4101.Founded w E)
    (a I L W B Slots P G Y O N : V) : ∃ R At J Z, Readout w a I L W B Slots P G Y O E N R At J Z := by
  obtain ⟨R,r⟩ := extensions H w a I L W B Slots P Y
  obtain ⟨At,at'⟩ := truth_relation H w P (fun j p => ∀ y, val R p y → row O j y)
    (.all (.imp (valF 6 1 0) (rowF 7 2 0))) (push R fun _ => O)
    (by intros; simp only [sat,valS,rowS,push])
  obtain ⟨J,j⟩ := atom_graph H w P N At
  obtain ⟨Z,z⟩ := boolean_eval H ma wf P G J
  exact ⟨R,At,J,Z,r,at',j,z⟩

theorem Readout.restrict (r : Readout w a I L W B Slots P G Y O E N R At J Z)
    {p q y : V} (pp : p ∈ P) (pq : sub p q) (v : val R q y) : val R p y := by
  obtain ⟨_,yy,g,F,U,qg,c⟩ := (r.1 q y).mp v
  exact (r.1 p y).mpr ⟨pp,yy,g,F,U,fun z zp => qg z (pq z zp),c⟩

theorem Readout.down (r : Readout w a I L W B Slots P G Y O E N R At J Z)
    {A d T : V} (sys : System w I L B Slots A d T P G) :
    ∀ j p q, j ∈ w → p ∈ P → q ∈ P → Below G q p → val At j p → val At j q := by
  intro j p q jw pp qp h v
  exact (r.2.1 j q).mpr ⟨jw,qp,fun _ vy => ((r.2.1 j p).mp v).2.2 _
    (r.restrict pp ((sys.collapse.2.2 q p).mp h).2.2 vy)⟩

end IU4101Sync

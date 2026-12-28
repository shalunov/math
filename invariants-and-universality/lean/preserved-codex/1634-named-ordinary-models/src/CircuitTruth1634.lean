import BorelLaw1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

def arbitraryEnv (M : ZFSet.{u}) : Env M (Nat → ZFSet.{u}) :=
  ⟨fun v => ∀ i, v i ∈ M,id⟩
def varSlot (M : ZFSet.{u}) (i : Nat) : Slot (arbitraryEnv M) (fun v => v i) :=
  ⟨i,fun _ h => ⟨rfl,h i⟩⟩

def variedLaw (M : ZFSet.{u}) (x : Nat → ZFSet.{u}) :=
  CircuitLaw M (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)

def variedTest (U : Space M) : Test (arbitraryEnv M) (variedLaw M) :=
  circuitTest U (varSlot M 0) (varSlot M 1) (varSlot M 2) (varSlot M 3) (varSlot M 4)
    (varSlot M 5) (varSlot M 6) (varSlot M 7) (varSlot M 8) (varSlot M 9)
    (varSlot M 10) (varSlot M 11) (varSlot M 12)

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions}

include B in
theorem varied_truth (g : Generic P G) (x : Nat → ZFSet.{u}) (h : Names P x) :
    variedLaw (extension P G) (fun i => val P G (x i)) ↔
      ∃ p ∈ G, Force P p x (variedTest B.space).code := by
  have u := generic_space B.axioms g
  have k : (variedTest u).code = (variedTest B.space).code := rfl
  rw [← forcing_truth B.axioms g _ h,← k]
  exact ((variedTest u).sound _ (fun i => (mem_extension P G _).mpr
    ⟨x i,(h i).1,(h i).2,rfl⟩)).symm

variable {a b V F σ A C W L R : ZFSet.{u}}

include B in
theorem circuit_persists (g : Generic P G)
    (bm : b ∈ M) (am : a ∈ M) (vm : V ∈ M) (fm : F ∈ M)
    (sm : σ ∈ M) (sn : HereditaryName P σ)
    (ma : A ∈ M) (na : HereditaryName P A) (mc : C ∈ M) (nc : HereditaryName P C)
    (mw : W ∈ M) (nw : HereditaryName P W) (ml : L ∈ M) (nl : HereditaryName P L)
    (mr : R ∈ M) (nr : HereditaryName P R)
    (h : CircuitLaw (extension P G) b a omega ∅ V F (val P G σ) one
      (val P G A) (val P G C) (val P G W) (val P G L) (val P G R)) :
    ∃ p ∈ G, ∀ {G' : Set P.Conditions}, Generic P G' → p ∈ G' →
      CircuitLaw (extension P G') b a omega ∅ V F (val P G' σ) one
        (val P G' A) (val P G' C) (val P G' W) (val P G' L) (val P G' R) := by
  have old {x} (m : x ∈ M) := checkName_mem P (B.axioms.basic.checkFragment P) m
  have c := hereditary_checkName P
  have r : Names P (fun _ => R) := fun _ => ⟨mr,nr⟩
  have n := (((((((r.more ml nl).more mw nw).more mc nc).more ma na).more
    (old (B.transitive B.bits one_digit)) (c _)).more sm sn).more (old fm) (c _)).more
    (old vm) (c _)
  have k := (((n.more (old (B.transitive B.nat omega_zero)) (c _)).more (old B.nat) (c _)).more
    (old am) (c _)).more (old bm) (c _)
  have iff (H : Set P.Conditions) (t : Generic P H) := varied_truth B t _ k
  have i := iff G g
  simp only [variedLaw,push,val_checkName P G g.nonempty] at i
  obtain ⟨p,u,a⟩ := i.mp h
  refine ⟨_,u,?_⟩
  intro H t y
  have j := iff H t
  simp only [variedLaw,push,val_checkName P H t.nonempty] at j
  exact j.mpr ⟨p,y,a⟩

end IU1634.Internal

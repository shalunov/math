import IU13BTailTestTransfer

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

variable {O : IU11121.Forcing.Order V.toSets} (M : Presentation O)

def Digital (t K y τ p q : V.obj) :=
  Short.Reads M t K y τ p q ∧
    ∃ A b π d r X Y v n, V.Map b V.omega A ∧ V.mem n V.omega ∧ real V d ∧
      (∃ D f, ReaderData V π d r X Y v n D f) ∧
      ∀ {G}, ∀ g : Generic O G,
        Reading.Transport (checkInclusion M g) (Stream V b G) (SetOf (extension M g) (g.name t)) ∧
        (∀ z, g.mem z (g.name K) ↔ real (extension M g) z ∧
          OnTrace (extension M g) (check M g π) (check M g d)
            (check M g r) (check M g X) (check M g Y) (check M g n) (SetOf (extension M g) z)) ∧
        real (extension M g) (g.name y) ∧
        ∀ i, V.mem i V.omega → (g.mem (check M g i) (g.name y) ↔ Scan V π v (Stream V b G) i)

theorem digital (m : V.Map b V.omega A) (e : V.mem n V.omega) (z : real V d)
    (le : Refines O q p)
    (real₀ : ∀ {G}, ∀ g : Generic O G, p ∈ G → real (extension M g) (g.name τ))
    (k : ∀ {G}, ∀ g : Generic O G,
        let I := Stream V b G
        (q ∈ G → OnTrace V π d r X Y n I) ∧ (OnTrace V π d r X Y n I → p ∈ G) ∧
        (OnTrace V π d r X Y n I → ∀ j, V.mem j V.omega →
          (g.mem (check M g j) (g.name τ) ↔ Scan V π v I j))) :
    ∃ t K y, Digital M t K y τ p q := by
  obtain ⟨t,K,y,c,l⟩ := TraceName.names M (n := n) (π := π) (d := d) (r := r) (v := v)
    (X := X) (Y := Y) m le real₀ k
  exact ⟨t,K,y,c,A,b,π,d,r,X,Y,v,n,m,e,z,reader_data _ _ _ _ _ _ z,l⟩

end IU13B1.Tail

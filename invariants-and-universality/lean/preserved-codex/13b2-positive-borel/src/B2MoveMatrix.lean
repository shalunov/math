import B2MoveAmbient
import RelayLineMeasurable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

def matrixOn (V : ZFCModel.{0}) (π B Q W : V.obj) :=
  (∀ w, V.mem w W → ∃ a b, V.mem a Q ∧ V.mem b Q ∧ w = V.ordered a b) ∧
  ∀ x y u v, V.mem x (C V) → V.mem y (C V) → V.mem u (C V) → V.mem v (C V) →
    (V.atPair W (V.ordered x y) (V.ordered u v) ↔ ∀ t, quartet V π x y u v t → V.mem t B)

theorem matrix_build (p : V.Product (C V) (C V) Q) (π B : V.obj) :
    ∃ W, matrixOn V π B Q W := by
  obtain ⟨W,r⟩ := V.relate Q Q (push π (push B (push (C V) (push V.empty (V.env V.one)))))
    (fun s => ∃ x y u v, s 0 = V.ordered x y ∧ s 1 = V.ordered u v ∧
      ∀ t, V.mem t (s 4) →
        (∃ a b, V.mem a (s 4) ∧ V.mem b (s 4) ∧
          (∀ n, V.mem n a ↔ (∃ i, V.mem i x ∧ Address V (s 2) (s 5) i n) ∨
            ∃ i, V.mem i y ∧ Address V (s 2) (s 6) i n) ∧
          (∀ n, V.mem n b ↔ (∃ i, V.mem i u ∧ Address V (s 2) (s 5) i n) ∨
            ∃ i, V.mem i v ∧ Address V (s 2) (s 6) i n) ∧
          (∀ n, V.mem n t ↔ (∃ i, V.mem i a ∧ Address V (s 2) (s 5) i n) ∨
            ∃ i, V.mem i b ∧ Address V (s 2) (s 6) i n)) → V.mem t (s 3))
    (by unfold Address; int16410)
  refine ⟨W,r.1,?_⟩
  intro x y u v mx my mu mv
  refine (r.2 _ _ ((p _).mpr ⟨_,_,mx,my,rfl⟩) ((p _).mpr ⟨_,_,mu,mv,rfl⟩)).trans ?_
  constructor
  · rintro ⟨i,j,k,l,a,b,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := x) (y := y) a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := u) (y := v) b
    exact fun w q => t w q.1 q.2
  exact fun d => ⟨x,y,u,v,rfl,rfl,fun t m q => d t ⟨m,q⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

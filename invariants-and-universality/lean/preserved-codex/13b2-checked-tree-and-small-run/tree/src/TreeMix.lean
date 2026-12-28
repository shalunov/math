import TreeTripleFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

def Arg (V : ZFCModel.{0}) (w o z : V.obj) := push w (push o (V.env z))

theorem dArg (V : ZFCModel.{0}) (φ : Formula) (E p w o z : Nat) :
    V.D (fun s => Interpret V (s E) (Arg V (s w) (s o) (s z)) φ (s p)) := by
  apply (dInterpret V φ E p (fun | 0 => w | 1 => o | _ => z)).congr
  intro s
  have h : (fun i => s ((fun | 0 => w | 1 => o | _ => z) i)) = Arg V (s w) (s o) (s z) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [h]

def CandidateNames (V : ZFCModel.{0}) (φ : Formula) (P E o z X : V.obj) :=
  ∀ p, V.mem p P → (∃ w, Interpret V E (Arg V w o z) φ p) →
    ∃ w, V.mem w X ∧ Interpret V E (Arg V w o z) φ p

def MixEntry (V : ZFCModel.{0}) (φ : Formula) (X E o z b p : V.obj) :=
  ∃ w t, V.mem w X ∧ V.atPair w b t ∧ V.atPair E p t ∧ Interpret V E (Arg V w o z) φ p

def Mixed (V : ZFCModel.{0}) (φ : Formula) (P E o z N : V.obj) :=
  ∃ X, CandidateNames V φ P E o z X ∧
    (∀ b p, V.atPair N b p ↔ MixEntry V φ X E o z b p) ∧
    ∀ i, V.mem i N → ∃ b p, i = V.ordered b p

theorem dMixEntry (V : ZFCModel.{0}) (φ : Formula) (X E o z b p : Nat) :
    V.D (fun s => MixEntry V φ (s X) (s E) (s o) (s z) (s b) (s p)) := by
  unfold MixEntry
  repeat first | apply dArg | apply D.atom | apply D.some | apply D.atPair | apply D.both

theorem dMixed (V : ZFCModel.{0}) (φ : Formula) (P E o z N : Nat) :
    V.D (fun s => Mixed V φ (s P) (s E) (s o) (s z) (s N)) := by
  unfold Mixed CandidateNames
  repeat first | apply dMixEntry | apply dArg | apply D.atom | apply D.some | apply D.atPair
               | apply D.both | apply D.every | apply D.imp | apply D.iff | apply D.orderedEq

variable {O : IU11121.Forcing.Order V.toSets} (B : Presentation O)

theorem mix (φ : Formula) (o z : V.obj) : ∃ N, Mixed V φ B.carrier B.edges o z N := by
  let rel : GroundRelation V := fun s p w => Interpret V (s 0) (Arg V w (s 1) (s 2)) φ p
  have d : InternallyCodedRelation V rel := fun ι p w => dArg V φ (ι 0) p w (ι 1) (ι 2)
  obtain ⟨X,h⟩ := ground_internal_witness_bound (ground_transitive_cover V) d
    (push B.edges (push o (V.env z))) B.carrier
  let Y := V.sUnion (V.sUnion (V.sUnion X))
  obtain ⟨N,r⟩ := V.relate Y B.carrier (push X (push B.edges (push o (V.env z))))
    (fun s => MixEntry V φ (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (dMixEntry V φ 5 6 7 8 0 1)
  change V.Rel Y B.carrier N (MixEntry V φ X B.edges o z) at r
  refine ⟨N,X,h,?_,?_⟩
  · intro b p
    constructor
    · intro a
      obtain ⟨_,_,i,j,k⟩ := r.1 _ a
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
      exact (r.2 _ _ i j).mp a
    intro a
    obtain ⟨w,t,m,k,l,_⟩ := show MixEntry V φ X B.edges o z b p from a
    have u : V.atPair (V.sUnion X) b t := (V.laws.union_spec _ _).mpr ⟨_,m,k⟩
    exact (r.2 _ _ (Cross.child_mem u) ((B.valid _).mpr (((B.edge _ _).mp l).1))).mpr a
  intro i n
  obtain ⟨_,_,_,_,v⟩ := r.1 _ n
  exact ⟨_,_,v⟩
end SyntaxAll

end IU13B2.Dyadic.InternalTree

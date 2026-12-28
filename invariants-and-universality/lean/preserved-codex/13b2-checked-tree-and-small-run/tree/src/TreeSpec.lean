import TreeSite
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

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

def Kid (V : ZFCModel.{0}) (N x : V.obj) := ∃ u v, V.mem u N ∧ V.mem v u ∧ V.mem x v

theorem kid : Kid V N x ↔ V.mem x (Cross.children V N) := by
  unfold Cross.children
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨u,v,j,l,m⟩
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,j,l⟩,m⟩
  rintro ⟨v,l,m⟩
  obtain ⟨u,j,k⟩ := (V.laws.union_spec _ _).mp l
  exact ⟨u,v,j,k,m⟩

def Spec (V : ZFCModel.{0}) (P E a N R T D : V.obj) :=
  (∀ p v, Row V T a p v ↔ V.mem p P ∧ Kid V N v ∧ Belongs V E p v N) ∧
  ∀ p i, Row V D a p i ↔ V.mem p P ∧ ∃ v u, i = V.ordered v u ∧
    Kid V N v ∧ Kid V N u ∧ test V E R p v u

def Cell (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T D : V.obj) :=
  ∃ P E N R, Site V Ω o a T D P E ∧ Presented V P E ∧
    Chosen V φ P E o b N ∧ Chosen V ψ P E o b R ∧ Spec V P E a N R T D

theorem dTest (V : ZFCModel.{0}) (E R p v u : Nat) :
    V.D (fun s => test V (s E) (s R) (s p) (s v) (s u)) :=
  dArg V Cross.entryF E p R v u

theorem dSpec (V : ZFCModel.{0}) (P E a N R T d : Nat) :
    V.D (fun s => Spec V (s P) (s E) (s a) (s N) (s R) (s T) (s d)) := by
  unfold Spec Kid
  repeat first | apply dTest | apply dRow | apply dBelongs | apply D.atom | apply D.orderedEq
               | apply D.both | apply D.iff | apply D.some | apply D.every

theorem dCell (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T d : Nat) :
    V.D (fun s => Cell V φ ψ (s Ω) (s o) (s b) (s a) (s T) (s d)) := by
  unfold Cell Presented
  repeat first | apply dSite | apply dChosen | apply dSpec | apply D.atom | apply D.atPair
               | apply D.both | apply D.imp | apply D.some | apply D.every

theorem spec {O : IU11121.Forcing.Order V.toSets} (Z : Presentation O)
    (l : Cross.LocalTables Z a N R T D₀) :
    Spec V Z.carrier Z.edges a N R T D₀ := by
  constructor
  · intro p v
    constructor
    · intro m
      have h := (l.carrier _ _ m).1
      obtain ⟨k,d⟩ := (l.valid _ _ h).mp m
      exact ⟨(Z.valid _).mpr h,kid.mpr k,
        (interpret_iff Z (.mem 0 1) (push v (V.env N)) h).mpr d⟩
    rintro ⟨m,k,d⟩
    have h := (Z.valid _).mp m
    exact (l.valid _ _ h).mpr ⟨kid.mp k,(interpret_iff Z _ _ h).mp d⟩
  intro p i
  constructor
  · intro m
    obtain ⟨h,v,u,e⟩ := l.edges _ _ m
    have k := (ordered_inj (M := V) e).2
    subst i
    obtain ⟨b,c,d⟩ := (l.comparison _ _ _ h).mp m
    exact ⟨(Z.valid _).mpr h,v,u,rfl,kid.mpr b,kid.mpr c,(interpret_iff Z _ _ h).mpr d⟩
  rintro ⟨m,v,u,rfl,k,b,d⟩
  have h := (Z.valid _).mp m
  exact (l.comparison _ _ _ h).mpr ⟨kid.mp k,kid.mp b,(interpret_iff Z _ _ h).mp d⟩
end Construction

end IU13B2.Dyadic.InternalTree

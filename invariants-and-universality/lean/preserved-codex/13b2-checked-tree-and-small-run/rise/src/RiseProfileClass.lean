import RiseReaderData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def ClassOf (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o β Z U : V.obj) :=
  (∃ p, V.mem p U) ∧ ∀ p, V.mem p U ↔ V.mem p P ∧ early V p β ∧
    ∃ A f n, Stamp V θ P L Γ H F o P β Z p A f n

theorem dClass (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o β Z U : Nat) :
    V.D (fun s => ClassOf V θ (s P) (s L) (s Γ) (s H) (s F) (s o) (s β) (s Z) (s U)) := by
  unfold ClassOf early support
  repeat first | apply dStamp | apply D.both | apply D.iff | apply D.every | apply D.some
               | apply D.imp | apply D.atPair | apply D.atom

theorem class_at (it : Iteration V P L T D₀) (ω : V.mem V.omega H) (s : V.sub P H)
    (r : Rule V H F) (θ : Formula) (Γ : V.obj) (m : V.mem p P) :
    ∃ β Z U, V.mem β V.omegaTwo ∧ V.mem U (V.power P) ∧ V.mem p U ∧
      ClassOf V θ P L Γ H F V.omega β Z U := by
  obtain ⟨B,j,u,d⟩ := it.supports _ m
  obtain ⟨β,b,y⟩ := strict_bound u (trans j (count_bound V))
  obtain ⟨Z,A,f,n,v⟩ := stamp_for ω s r θ L Γ β (refl _) m
  obtain ⟨U,t⟩ := V.cut P (push β (push Z (push P (push L (push Γ (push H (push F (V.env V.omega))))))))
    (fun w => early V (w 0) (w 1) ∧ ∃ A f n,
      Stamp V θ (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 3) (w 1) (w 2) (w 0) A f n)
    (by unfold early support
        repeat first | apply dStamp | apply D.both | apply D.every | apply D.some
                     | apply D.imp | apply D.atPair | apply D.atom)
  have l := (t p).mpr ⟨m,fun _ k => y _ ((d _).mp k),A,f,n,v⟩
  exact ⟨_,_,U,b,(V.laws.power_spec _ _).mpr (fun _ k => ((t _).mp k).1),l,⟨_,l⟩,t⟩

theorem class_master (sys : System V P L T D₀ φ₀ ψ₀) (c : Charts V θ₀ P L T D₀ Γ)
    (d : Validates V θ₀ P L Γ H F) (β₀ : V.mem β V.omegaTwo)
    (w : ClassOf V θ₀ P L Γ H F V.omega β Z U) :
    ∃ r, V.mem r P ∧ ∀ q, V.mem q U → V.atPair L r q := by
  obtain ⟨⟨p,i⟩,t⟩ := w
  obtain ⟨p₀,_,A,f,_,a,a₀,a₁,a₂,m,w,_,e,_,j⟩ := (t _).mp i
  have on' : V.Onto f V.omega A := by
    intro x y
    obtain ⟨z,r⟩ := w _ y
    exact ⟨_,(pair_domain m r).1,map_at m r⟩
  obtain ⟨a',bits⟩ := d A a a₀ a₁ a₂
  obtain ⟨r,k',ma⟩ := master sys a' p₀ (pair_domain m e).2
  refine ⟨_,ma.1,?_⟩
  intro q h
  obtain ⟨q₀,e₀,B,g,_,b,b₀,b₁,b₂,l,_,_,e',_,j'⟩ := (t _).mp h
  obtain ⟨rfl,z⟩ := reflected_profile sys.iter m l on' j j'
  have w' := twin sys c a'.2.2.2.2.2.2.2.1 bits ma m l (d B b b₀ b₁ b₂).1.2.2.1 z
    (ord_mem V.laws.omegaTwo_spec.1.1 β₀) (V.laws.omegaTwo_spec.1.1.1 _ β₀)
  apply (sys.iter.order _ _ ma.1 q₀).mpr
  intro x v l'
  exact w' _ _ _ ⟨_,e,e'⟩ p₀ q₀ ma.1 (sys.iter.orderOn.refl _ ma.1) k' _ _ (e₀ _ ⟨_,l'⟩) l'

end IU13B2.Dyadic.InternalTree.Rise

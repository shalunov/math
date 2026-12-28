import RiseDistinguish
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

def Quad (V : ZFCModel.{0}) (z a b c d : V.obj) :=
  ∃ t w, z = V.ordered t w ∧ t = V.ordered a b ∧ w = V.ordered c d

theorem quad_eq (k : Quad V z a b c d) (l : Quad V z i j x y) :
    a = i ∧ b = j ∧ c = x ∧ d = y := by
  obtain ⟨_,_,rfl,rfl,rfl⟩ := k
  obtain ⟨_,_,e,rfl,rfl⟩ := l
  obtain ⟨m,n⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
  exact ⟨rfl,rfl,ordered_inj (M := V) n⟩

def Chart (V : ZFCModel.{0}) (θ : Formula) (P L T D o a z : V.obj) :=
  ∃ Q E U F, Quad V z Q E U F ∧ Cut V P a Q ∧ Restricted V L Q E ∧ Presented V Q E ∧
    Separates V θ Q E U F o a T D

theorem dChart (V : ZFCModel.{0}) (θ : Formula) (P L T D o a z : Nat) :
    V.D (fun s => Chart V θ (s P) (s L) (s T) (s D) (s o) (s a) (s z)) := by
  obtain ⟨_,h⟩ := (show Uniform
    (fun M s => Chart M θ (s P) (s L) (s T) (s D) (s o) (s a) (s z)) by
    unfold Chart Quad Restricted Presented
    repeat first | apply separatesF | apply cutF | apply SyntaxAll.entryF | apply memF | apply pairF
                 | apply toF | apply SyntaxAll.cond | apply con | apply allF | apply exF)
  exact ⟨_,h V⟩

theorem chart_at (sys : System V P L T D₀ φ₀ ψ₀) (e : Encodes θ₀ Light) (i : V.mem a V.omegaTwo) :
    ∃ z, Chart V θ₀ P L T D₀ V.omega a z := by
  obtain ⟨Q,E,N,D,s,h,⟨_,_,_,_,x,_⟩,⟨_,_,_,_,y,_⟩,z⟩ := sys.cells _ i
  have l := restricted_site sys.base s i
  have r : Restricted V L Q E := by
    intro p q
    constructor
    · intro t
      obtain ⟨b,c⟩ := h.2.1 _ _ t
      exact ⟨b,c,(sys.base.2.2 _ _ ((l _).mp b).1 ((l _).mp c).1).mpr ((s.2.2 _ _ b c).mp t)⟩
    rintro ⟨b,c,t⟩
    exact (s.2.2 _ _ b c).mpr ((sys.base.2.2 _ _ ((l _).mp b).1 ((l _).mp c).1).mp t)
  have b := blank_at sys.iter l
  have weak (p) (m : V.mem p Q) := (r _ _).mpr ⟨m,b,
    (sys.iter.order _ _ ((l _).mp m).1 (blank sys.iter)).mpr
      (fun _ _ v => (V.laws.empty_spec _ v).elim)⟩
  obtain ⟨U,F,u⟩ := lamps V sys.firstCode sys.secondCode e Q E _ a T D₀ h b weak
    ⟨N,D,_,_,x,y,z⟩
  exact ⟨_,_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,l,r,h,u⟩

def Charts (V : ZFCModel.{0}) (θ : Formula) (P L T D Γ : V.obj) :=
  ∃ B, V.Map Γ V.omegaTwo B ∧ ∀ a, V.mem a V.omegaTwo →
    Chart V θ P L T D V.omega a (V.app Γ a)

theorem chart_all (sys : System V P L T D₀ φ₀ ψ₀) (e : Encodes θ₀ Light) :
    ∃ Γ, Charts V θ₀ P L T D₀ Γ := by
  let r : GroundRelation V := fun s => Chart V θ₀ (s 0) (s 1) (s 2) (s 3) (s 4)
  have d : InternallyCodedRelation V r := fun ι x y => dChart V θ₀ (ι 0) (ι 1) (ι 2) (ι 3) (ι 4) x y
  obtain ⟨B,h⟩ := ground_internal_witness_bound (ground_transitive_cover V) d
    (push P (push L (push T (push D₀ (V.env V.omega))))) V.omegaTwo
  obtain ⟨_,u⟩ := V.relate V.omegaTwo B (push P (push L (push T (push D₀ (V.env V.omega)))))
    (fun s => Chart V θ₀ (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply dChart)
  obtain ⟨Γ,m,f⟩ := select u (fun _ i => h _ i (chart_at sys e i))
  exact ⟨Γ,B,m,f⟩

end IU13B2.Dyadic.InternalTree.Rise

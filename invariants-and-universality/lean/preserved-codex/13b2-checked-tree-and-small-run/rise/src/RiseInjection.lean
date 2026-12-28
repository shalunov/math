import RiseLocalCode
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

theorem recover_original (w : ∀ x, support V p x → support V d x)
    (e : ∀ x y, V.atPair d x y → Recode V V.empty T D₀ p q x y) : Decode V V.empty p d := by
  intro x v
  constructor
  · intro k
    obtain ⟨y,m⟩ := w x ⟨v,k⟩
    obtain ⟨_,_,S,_,_,_,f,z,_⟩ := e x y m
    exact ⟨y,S,V.pair V.empty S,m,(z _).mpr (.inr (fun _ => V.laws.pair_spec _ _ _)),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inr rfl),(f _).mpr k⟩
  rintro ⟨y,t,m,i,j,l,h,u⟩
  obtain ⟨_,_,S,_,_,_,f,z,_⟩ := e x y i
  rcases (z _).mp j with ⟨_,_,_,rfl⟩|a
  · exact (unmarked V _ _ l).elim
  rcases (a _).mp h with rfl|rfl
  · exact (V.laws.empty_spec _ u).elim
  exact (f _).mp u

theorem inject_dense (sys : System V P L T D₀ φ₀ ψ₀) (i : V.mem p P) (j : V.mem q P)
    (l : V.atPair L q p) :
    ∃ d, V.mem d P ∧ V.atPair L d q ∧ (∀ x, support V d x ↔ support V q x) ∧ Decode V V.empty p d := by
  obtain ⟨d,g,m,e⟩ := recoded sys i j
  have t := tune sys j g m e
  have it := sys.iter
  have h : V.mem d P := by
    apply (it.conditions _).mpr
    refine ⟨g,?_⟩
    intro x w b
    obtain ⟨_,_,_,_,r,w',_⟩ := t x w b
    exact ⟨_,_,r,rfl,w'⟩
  refine ⟨d,h,(it.order _ _ h j).mpr ?_,m,recover_original ?_ e⟩
  · intro x v k
    obtain ⟨w,b⟩ := (m _).mpr ⟨_,k⟩
    obtain ⟨_,_,_,u,r,_,rfl,c⟩ := t x w b
    obtain rfl := ((it.conditions _).mp j).1.2.1 _ _ _ k u
    exact ⟨_,b,.inr ⟨_,r,c⟩⟩
  rintro x ⟨v,b⟩
  obtain ⟨_,a,_⟩ := (it.order _ _ j i).mp l x v b
  exact (m _).mpr ⟨_,a⟩

theorem embedded (sys : System V P L T D₀ φ₀ ψ₀) (h : Cut V P a Q)
    (e : Restricted V L Q E) : Embedded V Q E V.empty := by
  intro J j k p i
  obtain ⟨q,b,r⟩ := j.2 p i
  obtain ⟨t,u⟩ := (h _).mp (j.1 _ b)
  obtain ⟨d,v,l,m,w⟩ := inject_dense sys ((h _).mp i).1 t ((e _ _).mp r).2.2
  have z := (h _).mpr ⟨v,fun _ c => u _ ((m _).mp c)⟩
  exact ⟨d,k _ _ b ((e _ _).mpr ⟨z,j.1 _ b,l⟩),w⟩

end IU13B2.Dyadic.InternalTree.Rise

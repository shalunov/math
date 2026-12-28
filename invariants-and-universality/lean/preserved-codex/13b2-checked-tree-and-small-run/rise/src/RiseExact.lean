import RiseActivate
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

theorem always_active (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (b₀ : V.mem b Q) : ∃ n, V.atPair T b (V.ordered a n) := by
  obtain ⟨X,E,N,J,s,h,⟨α,H,o,g,l,_⟩,_,z⟩ := sys.cells _ ha
  have f := restricted_site sys.base s ha
  have eq := V.laws.ext X Q fun p => (f p).trans (k p).symm
  subst X
  have e : Restricted V L Q E := by
    intro p q
    constructor
    · intro r
      obtain ⟨i,l'⟩ := h.2.1 _ _ r
      exact ⟨i,l',(sys.base.2.2 _ _ ((k _).mp i).1 ((k _).mp l').1).mpr ((s.2.2 _ _ i l').mp r)⟩
    rintro ⟨i,l',r⟩
    exact (s.2.2 _ _ i l').mpr ((sys.base.2.2 _ _ ((k _).mp i).1 ((k _).mp l').1).mp r)
  obtain ⟨w,i⟩ := activated V sys.firstCode Q E h _ _ _ o g l (embedded sys k e)
    (fun _ m => ((sys.iter.conditions _).mp ((k _).mp m).1).1) _ b₀
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn k)) := ⟨Q,E,fun _ => Iff.rfl,e⟩
  have u : Belongs V E b w N := (interpret_iff M (.mem 0 1) (push w (V.env N)) b₀).mpr
    ⟨w,⟨_,self b₀,i⟩,.same _ _⟩
  exact ⟨w,(z.1 _ _).mpr ⟨b₀,kid.mpr (child_mem i),u⟩⟩

theorem exact_successor (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (u : Lift V Q R L a A)
    (i : V.mem p R) (j : V.mem p A) (l₀ : Bank13B2.Prefix V p a x)
    (b₀ : Reading.Master V Q L A b) (bx : V.atPair L b x) :
    ∃ q w, V.atPair L q p ∧ Bank13B2.Prefix V q a b ∧ V.atPair q a w ∧ Reading.Master V R L A q :=
  (fixed_prefix sys ha l k u i j l₀ b₀ bx).mpr (always_active sys ha l b₀.1)

open Reading
variable {π : V.obj}
theorem before_generic (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation O) (a τ : V.obj) (c : Count V a) (l : List Formula)
    (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ AllCuts V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∀ i Q R, V.mem i A → V.mem i V.omegaTwo → Cut V P i Q → Cut V P (V.succ i) R →
        ∀ p x y, V.mem p R → V.mem p A → Bank13B2.Prefix V p i x →
          Reading.Master V Q L A y → V.atPair L y x →
          ∃ q w, V.atPair L q p ∧ Bank13B2.Prefix V q i y ∧ V.atPair q i w ∧ Reading.Master V R L A q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,t,s⟩ := prepared sys M a τ c l params
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,t,s,fun i Q R m k b d _ _ _ u v e f j =>
    exact_successor sys k b d (t i m k Q R b d) u v e f j⟩

end IU13B2.Dyadic.InternalTree.Rise

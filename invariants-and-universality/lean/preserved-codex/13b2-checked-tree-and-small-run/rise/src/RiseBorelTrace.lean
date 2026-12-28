import RisePieceTraces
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


theorem borel_part (c : ContinuousCover V r g H) (m : V.mem j V.omega)
    (b : PartOf V V.omega (C V) A H r j B) (a : ContinuousTests V A) : BorelC V B := by
  obtain ⟨z,u,_⟩ := c.2 _ m
  obtain ⟨O,o⟩ := V.cut (C V) (push V.omega (push (C V) (push r (V.env j))))
    (fun s => ¬ Piece V (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply D.neg; apply piece_def)
  change ∀ x, V.mem x O ↔ V.mem x (C V) ∧ ¬ Piece V V.omega (C V) r j x at o
  have op : COpen V O := by
    refine ⟨fun _ h => ((o _).mp h).1,?_⟩
    intro x i
    obtain ⟨k,d,h⟩ := u _ ((o _).mp i).2
    exact ⟨_,d,fun _ y l => (o _).mpr ⟨y,h _ l⟩⟩
  obtain ⟨K,t⟩ := V.cut (C V) (V.env O) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x K ↔ V.mem x (C V) ∧ ¬ V.mem x O at t
  obtain ⟨X,w⟩ := V.cut (C V) (push A (V.env (V.app H j)))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 1) (s 0) y) (by int16410)
  have wt : TraceOf V A (V.app H j) X := by
    intro x
    refine (w x).trans (and_congr_right fun i => ?_)
    exact ⟨fun ⟨_,p,q⟩ => (map_at z.1 p).symm ▸ q,fun h => ⟨_,(z.1.2 _ i).2,h⟩⟩
  refine ⟨fun _ i => ((b _).mp i).1,?_⟩
  intro S s
  apply s.2.2.2.1 _ _ _ (s.2.2.1 _ _ (s.2.1 _ op) t) ((a _ z _ wt).2 _ s)
  intro x
  rw [part_iff c m b,t,o,wt]
  exact ⟨fun ⟨i,m',e⟩ => ⟨⟨i,fun n => n.2 m'⟩,i,e⟩,
    fun ⟨⟨i,n⟩,_,e⟩ => ⟨i,Classical.byContradiction fun y => n ⟨i,y⟩,e⟩⟩

theorem borel_trace (d : RealizedSeries V f r g H) (a : ContinuousTests V A) :
    ∃ B F, BorelC V B ∧ V.Map F V.omega (V.power (C V)) ∧
      (∀ j, V.mem j V.omega → PartOf V V.omega (C V) A H r j (V.app F j)) ∧
      UnionOf V F B ∧ ∀ x y, V.mem x (C V) → V.atPair f x y → (V.mem x B ↔ V.atPair A x y) := by
  obtain ⟨F,h,p⟩ := trace_parts V A H r
  obtain ⟨B,z⟩ := union_of h
  have c := d.2.2.1
  refine ⟨_,_,borel_union h (fun _ m => borel_part c m (p _ m) a) z,h,p,z,?_⟩
  intro x y m w
  obtain ⟨i,j,l,u⟩ := d.2.2.2 _ _ w
  have eq (k) (q : V.mem k V.omega) (e : Piece V V.omega (C V) r k x) :=
    ((c.2 _ q).2.2 x m e).1.trans (map_at d.2.1.1 i)
  rw [z]
  constructor
  · rintro ⟨k,q,t⟩
    obtain ⟨_,e,b⟩ := (part_iff c q (p _ q) _).mp t
    exact eq k q e ▸ b
  intro t
  have e := in_piece l u
  exact ⟨j,l,(part_iff c l (p _ l) _).mpr ⟨m,e,(eq _ l e).symm ▸ t⟩⟩

end IU13B2.Dyadic.InternalTree.Rise

import RiseRealized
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

def PieceAgreement (V : ZFCModel.{0}) :=
  ∀ x y, V.Map x V.omegaOne (C V) → V.InjOn x V.omegaOne → V.Map y V.omegaOne (C V) →
    ∃ r g H f j, RealizedSeries V f r g H ∧ V.mem j V.omega ∧ PieceMatch V r x y (V.app H j) j

theorem piece_agreement (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    PieceAgreement (extension M g) := by
  intro x y m h n
  have c : Bank13B2.Club V V.omegaTwo :=
    ⟨refl _,fun _ u => ⟨_,next_coord u,end_mem _ _⟩,fun _ i _ => i⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,t,o⟩ := successor_match sys hc M g m h n c
  obtain ⟨i,k,r,v,H,_,d⟩ := realize_factor z t
  obtain ⟨j,j₀,p⟩ := cover_match d.1 d.2.1 d.2.2.1 m n (o i k).2 (fun _ _ u => (d.2.2.2 _ _ u).2)
  exact ⟨r,v,H,_,j,d,j₀,p⟩

def AssertionI (V : ZFCModel.{0}) :=
  ∀ D f, V.sub D (C V) → V.Equinum D V.omegaOne → V.Map f D (C V) →
    ∃ h B, ContinuousBits V h ∧ ¬ Count V B ∧
      ∀ x, V.mem x B ↔ V.mem x D ∧ V.app h x = V.app f x

theorem assertion_I (u : PieceAgreement V) : AssertionI V := by
  rintro D f s ⟨_,m,i,o⟩ l
  obtain ⟨x,a,b,_,_⟩ := ZFCModel.inverse m i o
  obtain ⟨_,q⟩ := V.relate V.omegaOne (C V) (push x (V.env f))
    (fun t => ∃ z, V.atPair (t 2) (t 0) z ∧ V.atPair (t 3) z (t 1)) (by int16410)
  obtain ⟨y,y₀,z⟩ := select q (fun _ k => ⟨_,(l.2 _ (a.2 _ k).1).1,_,(a.2 _ k).2,(l.2 _ (a.2 _ k).1).2⟩)
  obtain ⟨_,_,H,_,j,w,j₀,d⟩ := u x y ⟨a.1,fun _ k => ⟨s _ (a.2 _ k).1,(a.2 _ k).2⟩⟩ b y₀
  have c := (w.2.2.1.2 j j₀).1
  let h := V.app H j
  obtain ⟨B,e⟩ := V.cut D (push h (V.env f))
    (fun t => ∃ v, V.atPair (t 1) (t 0) v ∧ V.atPair (t 2) (t 0) v) (by int16410)
  have r (t) : V.mem t B ↔ V.mem t D ∧ V.app h t = V.app f t := by
    refine (e _).trans (and_congr_right fun k => ?_)
    exact ⟨fun ⟨_,p,q⟩ => (map_at c.1 p).trans (map_at l q).symm,
      fun m => ⟨_,(c.1.2 _ (s _ k)).2,m.symm ▸ (l.2 _ k).2⟩⟩
  refine ⟨h,B,c,?_,r⟩
  intro small'
  obtain ⟨J,t⟩ := V.cut V.omegaOne (push x (V.env B))
    (fun e => ∃ z, V.mem z (e 2) ∧ V.atPair (e 1) (e 0) z) (by int16410)
  have inc : V.sub J V.omegaOne := fun _ v => ((t _).mp v).1
  obtain ⟨_,g⟩ := V.relate J B (V.env x) (fun e => V.atPair (e 2) (e 0) (e 1)) (by int16410)
  have sm := trans (disjoint_codes g (fun _ p => ((t _).mp p).2)
    (fun _ _ _ k p _ v w => b _ _ (inc _ k) (inc _ p) ((map_at a v).trans (map_at a w).symm))) small'
  obtain ⟨i,k,e⟩ := first_bound inc sm
  obtain ⟨n,n₀,p,_,w⟩ := d _ k
  obtain ⟨_,v,m⟩ := z _ n₀
  obtain rfl := map_at a v
  have o := (r _).mpr ⟨(a.2 _ n₀).1,(map_at c.1 w).trans (map_at l m).symm⟩
  have a₀ := e _ ((t _).mpr ⟨n₀,_,o,(a.2 _ n₀).2⟩)
  exact not_self (V.laws.omegaOne_spec.1.1.2.1 _ k _ a₀ _ p)

end IU13B2.Dyadic.InternalTree.Rise

import RiseTraceOld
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


def TracedAt (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (a : V.obj) :=
  ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a, ∃ X Y U S, Mounted s X Y U S ∧
    let K := s.world g
    let E := extension M g
    let v := checkInclusion M g
    ∃ j : Inclusion K E,
      (∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = v.j x) ∧
      (∀ x, j.j ((s.before g).name x) =
        interpret E (j.j (filterObj s.site (s.before g))) (v.j x)) ∧
      CH K ∧ j.j K.omegaOne = E.omegaOne ∧ j.j K.omegaTwo = E.omegaTwo ∧
      ∃ B f, K.Rel (C K) (C K) B (fun x y => E.atPair A (j.j x) (j.j y)) ∧
        K.Map f (C K) (C K) ∧ (∀ x, K.mem x (C K) → j.j (K.app f x) = E.app F (j.j x)) ∧
        ∃ W : Stock K, ∃ z : Generic (tripleOrder W) (s.active g W), FactorTower j W z ∧
          ∃ i : Inclusion (Ext (factor_first z)) E, (∀ t, i.j (ck (factor_first z) t) = j.j t) ∧
          ∃ r u H Z T, FromStems i (secondFilter z) r ∧ RealizedSeries E (i.j (Dyadic.F (factor_first z))) r u H ∧
            ZeroRule E u ∧ OldTrace j B u Z ∧ E.Map T E.omega (E.power (C E)) ∧
            (∀ n, E.mem n E.omega → PartOf E E.omega (C E) A H r n (E.app T n)) ∧ UnionOf E T Z

theorem trace_at (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (t : ContinuousTests (extension M g) A)
    (ha : V.mem a V.omegaTwo) (z : ReflectsAt sys M g A F a) : TracedAt sys M g A F a := by
  obtain ⟨Q,c,h,j,u,_,v,hc,one,two,B,f,b,w,y⟩ := z
  obtain ⟨R,e⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_,_,_,_,m⟩ := mount sys ha c e
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨p,d⟩ := active_tower s m M g j v W
  obtain ⟨i,k,r,l,H,a₀,o⟩ := realize_factor p d
  obtain ⟨Z,T,x,r₀,q,n⟩ := trace_old (e := j) (factor_first p) i k o t b
  exact ⟨_,_,s,_,_,_,_,m,j,u,v,hc,one,two,B,f,b,w,y,W,p,d,i,k,r,l,H,Z,T,a₀,o,
    zero_rule (factor_first p) i k o,x,r₀,q,n⟩

theorem trace_club (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (f : (extension M g).Map F (C (extension M g)) (C (extension M g)))
    (t : ContinuousTests (extension M g) A) (c₀ : Bank13B2.Club V C₀) :
    ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧
      ∀ a, V.mem a B → V.Cofinality V.omegaOne a → TracedAt sys M g A F a := by
  obtain ⟨B,b,c,h⟩ := reflect_club sys hc M g A F f c₀
  exact ⟨_,b,c,fun _ y z => trace_at sys M g t (b.sub _ y) (h _ y z)⟩

end IU13B2.Dyadic.InternalTree.Rise

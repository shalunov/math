import RiseTripleTest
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

def EntryTest {V E : ZFCModel.{0}} (j : Inclusion V E) (A : Stock V) (r g : E.obj) (x : V.obj) :=
  Triple A x ∧ ∃ p s H, x = V.ordered p (V.ordered s H) ∧ TripleTest E r g (j.j p) (j.j s) (j.j H)

theorem entry_test {Z : Set V.obj} (z : Generic (tripleOrder A') Z)
    (j : Inclusion (Ext (factor_first z)) W') (k : ∀ t, j.j (ck (factor_first z) t) = e.j t)
    {r g S : W'.obj} (w : FromStems j (secondFilter z) r)
    (d : RealizedSeries W' (j.j (Dyadic.F (factor_first z))) r g S) (x : V.obj) :
    x ∈ Z ↔ EntryTest e A' r g x := by
  constructor
  · intro i
    have a := z.valid _ i
    obtain ⟨p,s,H,_,_,_,rfl⟩ := split_triple A' a
    exact ⟨a,_,_,_,rfl,(triple_test z j k w d a).mp i⟩
  rintro ⟨h,_,_,_,rfl,m⟩
  exact (triple_test z j k w d h).mpr m

theorem successor_test (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s X Y U S)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) :
    let E := extension M g
    ∃ j : Inclusion (s.world g) E,
      (∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x) ∧
      (∀ x, j.j ((s.before g).name x) =
        interpret E (j.j (filterObj s.site (s.before g))) ((checkInclusion M g).j x)) ∧
      ∃ z : Generic (tripleOrder A) (s.active g A),
      ∃ i : Inclusion (Ext (factor_first z)) E, (∀ t, i.j (ck (factor_first z) t) = j.j t) ∧
      ∃ r v H, FromStems i (secondFilter z) r ∧ RealizedSeries E (i.j (Dyadic.F (factor_first z))) r v H ∧
        ZeroRule E v ∧ (∀ x, x ∈ s.active g A ↔ EntryTest j A r v x) ∧
        ∀ p x, V.mem p R → Bank13B2.Prefix V p a x →
          (p ∈ segment V G R ↔ x ∈ segment V G Q ∧
            ∀ t, V.atPair p a t → EntryTest j A r v ((s.before g).name t)) := by
  intro E
  obtain ⟨j,k,_,e⟩ := segment_inclusion M g s.site (s.before g)
  obtain ⟨_,_,_,_,t,_,_⟩ := m.evaluated g A
  obtain ⟨z,u⟩ := active_tower s m M g j e A
  obtain ⟨i,b,r,v,H,w,d⟩ := realize_factor z u
  have q := entry_test z i b w d
  refine ⟨j,k,e,z,i,b,r,v,H,w,d,zero_rule (factor_first z) i b d,q,?_⟩
  intro p x a h
  exact (t _ _ a h).trans (and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => q _)

end IU13B2.Dyadic.InternalTree.Rise

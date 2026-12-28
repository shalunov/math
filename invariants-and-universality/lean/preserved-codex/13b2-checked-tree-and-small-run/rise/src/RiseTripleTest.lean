import RiseSecondTest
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

theorem first_test (b : Generic (first V) G) (j : Inclusion (Ext b) W')
    (k : ∀ t, j.j (ck b t) = e.j t)
    {r g H : W'.obj} (d : RealizedSeries W' (j.j (Dyadic.F b)) r g H)
    (u : Valid V p) : p ∈ G ↔ W'.sub (e.j p) g := by
  have sub : W'.sub (j.j (Dyadic.F b)) g := by
    intro t h
    obtain ⟨_,l,rfl⟩ := (lift_map j (f_total b)).1 _ h
    exact (d.2.2.2 _ _ ((lift_map j (f_total b)).2 _ l).2).1
  rw [Dyadic.recover b u,←k]
  apply (transferSub j (ck b p) (Dyadic.F b)).symm.trans
  refine ⟨fun h => down h sub,?_⟩
  intro m t h
  obtain ⟨_,a,rfl⟩ := (j.members _ _).mp h
  obtain ⟨_,c,rfl⟩ := ((emb b).members _ _).mp a
  obtain ⟨x,y,i,_,rfl⟩ := u.1 _ c
  have z := ((emb b).mem _ _).mpr i
  have v := (j.graph _ _ _).mpr ((f_total b).2 _ z).2
  have v' : W'.atPair g (j.j (ck b x)) (j.j (ck b y)) := by
    change W'.atPair g (j.j ((emb b).j x)) (j.j ((emb b).j y))
    unfold Sets.atPair
    rw [←j.ordered,←(emb b).ordered]
    exact m _ h
  have w := (map_at d.2.1.1 v').symm.trans (map_at d.2.1.1 (sub _ v))
  rw [(emb b).ordered,j.ordered]
  exact (show W'.atPair (j.j (Dyadic.F b)) (j.j (ck b x)) (j.j (ck b y)) from w.symm ▸ v)

def TripleTest (V : ZFCModel.{0}) (r g p s H : V.obj) :=
  V.sub p g ∧ Compare V V.omega (C V) g r H s H

theorem triple_test {Z : Set V.obj} (z : Generic (tripleOrder A') Z)
    (j : Inclusion (Ext (factor_first z)) W') (k : ∀ t, j.j (ck (factor_first z) t) = e.j t)
    {r g S : W'.obj} (w : FromStems j (secondFilter z) r)
    (d : RealizedSeries W' (j.j (Dyadic.F (factor_first z))) r g S)
    (a : Triple A' (V.ordered p (V.ordered s H))) :
    V.ordered p (V.ordered s H) ∈ Z ↔ TripleTest W' r g (e.j p) (e.j s) (e.j H) := by
  let b := factor_first z
  have u := triple_simple.mp a
  have old : PairOK (refresh A' b) (ck b s) (ck b H) := by
    apply (stock_pair _ _ _).mp
    change (Ext b).mem ((Ext b).ordered ((emb b).j s) ((emb b).j H)) _
    rw [←(emb b).ordered]
    exact ((emb b).mem _ _).mpr u.2.1
  have h := stem_test (A' := refresh A' b) (B' := real_assignment b) (factor_second z) w d old
  rw [k,k] at h
  apply Iff.trans _ (and_congr (first_test b j k d u.1) h)
  have y := joint_iff (g := b) (Y := secondFilter z) a
  rw [factor_eq z,(emb b).ordered] at y
  exact y

end IU13B2.Dyadic.InternalTree.Rise

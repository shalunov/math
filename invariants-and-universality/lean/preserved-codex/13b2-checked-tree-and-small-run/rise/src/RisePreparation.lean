import RiseFresh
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

theorem collapse_onto (g : Generic (first V) G)
    (m : V.Map f V.omegaOne (C V)) (i : V.InjOn f V.omegaOne)
    {x : (Ext g).obj} (h : (Ext g).mem x (C (Ext g))) :
    ∃ n, V.mem n V.omegaOne ∧ (Ext g).app (Dyadic.F g) (ck g (V.app f n)) = x := by
  obtain ⟨z,w,rfl⟩ := all_reals_old g h
  obtain ⟨_,r⟩ := V.relate V.omegaOne (C V) (V.env z) (fun s => s 1 = s 2) (by int16410)
  obtain ⟨_,l,v⟩ := select r (fun _ _ => ⟨_,w,rfl⟩)
  obtain ⟨n,k,_,a⟩ := generic_match g m i l V.laws.omegaOne_spec.2.1
  exact ⟨n,k,a.trans (congrArg _ (v n k))⟩

theorem preparation_CH (g : Generic (first V) G) : CH (Ext g) := by
  let E := Ext g
  let e := checkInclusion (pres V) g
  obtain ⟨f,m,i⟩ := many_reals V
  have r := lift_map e m
  have w := real_assignment g
  obtain ⟨_,q⟩ := E.relate (C E) (e.j V.omegaOne) (push (e.j f) (E.env (Dyadic.F g)))
    (fun s => ∃ y, E.atPair (s 2) (s 1) y ∧ E.atPair (s 3) y (s 0)) (by int16410)
  change E.Rel (C E) (e.j V.omegaOne) _ (fun a b => ∃ y, E.atPair (e.j f) b y ∧
    E.atPair (Dyadic.F g) y a) at q
  apply ZFCModel.antisymm _ (many_reals E)
  have o : e.j V.omegaOne = E.omegaOne := collapse_one g
  rw [←o]
  apply disjoint_codes q
  · intro x h
    obtain ⟨n,n₀,u⟩ := collapse_onto g m i h
    exact ⟨_,(e.mem _ _).mpr n₀,_,(e.graph _ _ _).mpr (m.2 _ n₀).2,
      u ▸ (w.2 _ (old_real e (m.2 _ n₀).1)).2⟩
  rintro x y _ _ _ _ ⟨_,u,b⟩ ⟨_,l,d⟩
  obtain rfl := (map_at r u).symm.trans (map_at r l)
  exact (map_at w b).symm.trans (map_at w d)

theorem preparation (V : ZFCModel.{0}) :
    (∃ p, (first V).valid p) ∧
    (∀ f, Desc V f → ∃ q, ∀ n, V.mem n V.omega → Refines (first V) q (V.app f n)) ∧
    ∀ {G : Set V.obj} (g : Generic (first V) G), ck g V.omegaOne = (Ext g).omegaOne ∧
      ck g (C V) = C (Ext g) ∧ CH (Ext g) := by
  obtain ⟨p,t,_⟩ := weakest V
  refine ⟨⟨p,t⟩,?_,fun g => ⟨collapse_one g,real_space g,preparation_CH g⟩⟩
  intro f d
  obtain ⟨q,_,_,_,_,_,_,_,h⟩ := countably_closed d
  exact ⟨q,h⟩

end IU13B2.Dyadic.InternalTree.Rise

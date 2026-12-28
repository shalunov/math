import RiseRegularList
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

theorem three_tables (m : V.Map D V.omegaTwo U) (s : StageList V Y R H D)
    (v : V.Map F (C V) (C V)) (A : V.obj) : ∃ X Y' Z, ThreeTables V D A F X Y' Z := by
  obtain ⟨I,t⟩ := V.cartesian V.omegaOne V.omega
  obtain ⟨J,u⟩ := V.cartesian V.omegaOne V.omegaOne
  obtain ⟨X,l⟩ := V.relate V.omegaTwo I (V.env D)
    (fun z => ∃ i n f x, z 1 = V.ordered i n ∧ V.atPair (z 2) (z 0) f ∧ V.atPair f i x ∧ V.mem n x)
    (by int16410)
  obtain ⟨Y',p⟩ := V.relate V.omegaTwo I (push D (V.env F))
    (fun z => ∃ i n f x y, z 1 = V.ordered i n ∧ V.atPair (z 2) (z 0) f ∧ V.atPair f i x ∧
      V.atPair (z 3) x y ∧ V.mem n y) (by int16410)
  obtain ⟨Z,q⟩ := V.relate V.omegaTwo J (push D (V.env A))
    (fun z => ∃ i j f x y, z 1 = V.ordered i j ∧ V.atPair (z 2) (z 0) f ∧ V.atPair f i x ∧
      V.atPair f j y ∧ V.atPair (z 3) x y) (by int16410)
  refine ⟨X,Y',Z,?_⟩
  intro b i b₀ i₀
  have k := (m.2 _ b₀).2
  have d := (s _ b₀).1
  have h := d.2 _ i₀
  refine ⟨?_,?_,?_⟩
  · intro n n₀
    apply Iff.trans _ (l.2 _ _ b₀ ((product_entry t _ _).mpr ⟨i₀,n₀⟩)).symm
    refine ⟨fun r => ⟨_,_,_,_,rfl,k,h.2,r⟩,?_⟩
    rintro ⟨_,_,_,_,e,a,w,r⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain rfl := map_at m a
    obtain rfl := map_at d w
    exact r
  · intro n n₀
    apply Iff.trans _ (p.2 _ _ b₀ ((product_entry t _ _).mpr ⟨i₀,n₀⟩)).symm
    refine ⟨fun r => ⟨_,_,_,_,_,rfl,k,h.2,(v.2 _ h.1).2,r⟩,?_⟩
    rintro ⟨_,_,_,_,_,e,a,w,y,r⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain rfl := map_at m a
    obtain rfl := map_at d w
    obtain rfl := map_at v y
    exact r
  intro j j₀
  apply (q.2 _ _ b₀ ((product_entry u _ _).mpr ⟨i₀,j₀⟩)).trans
  refine ⟨?_,fun r => ⟨_,_,_,_,_,rfl,k,h.2,(d.2 _ j₀).2,r⟩⟩
  rintro ⟨_,_,_,_,_,e,a,w,y,r⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain rfl := map_at m a
  obtain rfl := map_at d w
  obtain rfl := map_at d y
  exact r

end IU13B2.Dyadic.InternalTree.Rise

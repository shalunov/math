import RisePreparationSize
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


variable {I : V.obj}

def ValueSet (V : ZFCModel.{0}) (T U x B : V.obj) :=
  ∀ z, V.mem z B ↔ V.mem z T ∧ ∃ i p t, z = V.ordered i p ∧ t = V.ordered x i ∧ V.atPair U t p

theorem value_bound (M : Presentation O) (g : Generic O G)
    (t : V.Product I M.carrier T)
    (m : (extension M g).AtMost ((checkInclusion M g).j X) ((checkInclusion M g).j I)) :
    V.AtMost X (V.power T) := by
  let e := checkInclusion M g
  obtain ⟨f,l,z⟩ := m
  obtain ⟨τ,rfl⟩ := as_name g f
  obtain ⟨Y,y⟩ := V.cartesian X I
  obtain ⟨U,h⟩ := Cross.digits M Y τ
  obtain ⟨_,r⟩ := V.relate X (V.power T) (push T (V.env U))
    (fun s => ValueSet V (s 2) (s 3) (s 0) (s 1)) (by unfold ValueSet; int16410)
  change V.Rel X (V.power T) _ (ValueSet V T U) at r
  have entry (x i) (a : V.mem x X) (b : V.mem i I) :
      Bank13B2.read V G U (V.ordered x i) ↔ (extension M g).atPair (g.name τ) (e.j x) (e.j i) := by
    unfold Sets.atPair
    rw [←e.ordered]
    exact (digit_mem M h g ((product_entry y _ _).mpr ⟨a,b⟩)).symm
  apply disjoint_codes r
  · intro x _
    obtain ⟨B,b⟩ := V.cut T (push U (V.env x)) (fun s =>
      ∃ i p t, s 0 = V.ordered i p ∧ t = V.ordered (s 2) i ∧ V.atPair (s 1) t p) (by int16410)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((b _).mp m).1),b⟩
  intro x w B a b _ q u
  have k := (e.mem _ _).mpr a
  obtain ⟨i,i₀,a₀⟩ := (e.members _ _).mp (l.2 _ k).1
  obtain ⟨p,j,d⟩ := (entry _ _ a i₀).mpr (by rw [a₀]; exact (l.2 _ k).2)
  have n := (q _).mpr ⟨(product_entry t _ _).mpr ⟨i₀,(M.valid _).mpr (g.valid _ j)⟩,
    i,p,_,rfl,rfl,d⟩
  obtain ⟨_,_,_,_,eq,rfl,s⟩ := (u _).mp n
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact e.inj _ _ (z _ _ k ((e.mem _ _).mpr b)
    (a₀.symm.trans (map_at l ((entry _ _ b i₀).mp ⟨_,j,s⟩)).symm))

end IU13B2.Dyadic.InternalTree.Rise

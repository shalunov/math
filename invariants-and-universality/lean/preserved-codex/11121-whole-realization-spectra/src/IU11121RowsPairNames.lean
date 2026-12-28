import IU11121RowsStemAlphabet
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

def UnorderedNames (V : ZFCModel.{0}) (C x y T : V.obj) :=
  ∀ z, V.mem z T ↔ ∃ w p, (w = x ∨ w = y) ∧ V.mem p C ∧ z = V.ordered w p

theorem unordered_names (V : ZFCModel.{0}) (C x y : V.obj) :
    ∃ T, UnorderedNames V C x y T := by
  obtain ⟨T,t⟩ := V.cartesian (V.pair x y) C
  refine ⟨T,fun z => (t z).trans ?_⟩
  simp only [V.laws.pair_spec]

theorem UnorderedNames.eval (P : Presentation O) (g₀ : Generic O G₀)
    (h : UnorderedNames V P.carrier x y T) :
    g₀.name T = (extension P g₀).pair (g₀.name x) (g₀.name y) := by
  apply (extension P g₀).laws.ext
  intro v
  refine Iff.trans ?_ ((extension P g₀).laws.pair_spec _ _ _).symm
  refine (g₀.members v T).trans ?_
  constructor
  · rintro ⟨w,p,_,wp,rfl⟩
    obtain ⟨a,b,u,_,e⟩ := (h _).mp wp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact u.imp (congrArg g₀.name) (congrArg g₀.name)
  obtain ⟨p,gp⟩ := g₀.nonempty
  have mp := (P.valid _).mpr (g₀.valid _ gp)
  rintro (rfl|rfl)
  · exact ⟨x,p,gp,(h _).mpr ⟨x,p,.inl rfl,mp,rfl⟩,rfl⟩
  exact ⟨y,p,gp,(h _).mpr ⟨y,p,.inr rfl,mp,rfl⟩,rfl⟩

def OrderedNames (V : ZFCModel.{0}) (C x y T : V.obj) :=
  ∃ a b, UnorderedNames V C x x a ∧ UnorderedNames V C x y b ∧ UnorderedNames V C a b T

theorem ordered_names (V : ZFCModel.{0}) (C x y : V.obj) :
    ∃ T, OrderedNames V C x y T := by
  obtain ⟨a,u⟩ := unordered_names V C x x
  obtain ⟨b,v⟩ := unordered_names V C x y
  obtain ⟨T,h⟩ := unordered_names V C a b
  exact ⟨T,a,b,u,v,h⟩

theorem OrderedNames.eval (P : Presentation O) (g₀ : Generic O G₀)
    (h : OrderedNames V P.carrier x y T) :
    g₀.name T = (extension P g₀).ordered (g₀.name x) (g₀.name y) := by
  obtain ⟨_,_,u,v,t⟩ := h
  rw [t.eval P g₀,u.eval P g₀,v.eval P g₀]
  rfl

end
end IU11121.Spectra.FreshRows

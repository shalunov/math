import WeftColumnBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

def pairRow (V : ZFCModel.{0}) (π z k i j : V.obj) :=
  ∃ n, Address V π i j n ∧ Bit V π z k n

def deck (V : ZFCModel.{0}) (Ω π z a b c L K i : V.obj) :=
  V.Rel Ω Ω L (pairRow V π z a) ∧ V.Rel Ω Ω K (pairRow V π z b) ∧
    V.mem i Ω ∧ ∀ n, V.mem n Ω → (Bit V π z c n ↔ n = i)

def savedGraph (V : ZFCModel.{0}) (Ω π z a b c L K i : V.obj) :=
  deck V Ω π z a b c L K i ∧
    ∃ R f, V.Map f Ω R ∧ ∀ j k u v, V.mem j Ω → V.mem k Ω → V.atPair L j k →
      V.atPair f j u → V.atPair f k v → V.mem v u

theorem saved_iff :
    savedGraph V V.omega π z V.empty V.one V.two L K i ↔
    deck V V.omega π z V.empty V.one V.two L K i ∧ ∃ R f, Circuit V V.omega L R f := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨R,f,m,c⟩
    exact ⟨R,f,refl_bound V _,m,fun j k b u l =>
      c _ _ _ _ b u l (m.2 _ b).2 (m.2 _ u).2⟩
  rintro ⟨R,f,_,m,c⟩
  refine ⟨R,f,m,?_⟩
  intro j k u v p q h x y
  rw [←map_at m x,←map_at m y]
  exact c _ _ p q h

theorem pair_row_read (d : Grid V π) (m : V.mem i V.omega) (b : V.mem j V.omega)
    (h : ∀ n, V.mem n V.omega → (Bit V π z k n ↔ codePair V π L n)) :
    pairRow V π z k i j ↔ V.atPair L i j := by
  constructor
  · rintro ⟨n,v,w⟩
    obtain ⟨_,_,r,a⟩ := (h _ (pair_domain d.choose_spec.2.1 (address_iff.mp v)).2).mp w
    obtain ⟨rfl,rfl⟩ := d.unique v a
    exact r
  intro t
  obtain ⟨_,u,v⟩ := d.total m b
  exact ⟨_,v,(h _ u).mpr ⟨_,_,t,v⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

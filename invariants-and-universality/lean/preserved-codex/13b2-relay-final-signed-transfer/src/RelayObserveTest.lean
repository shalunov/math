import RelayObserveStage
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def accepts (V : ZFCModel.{0}) (F p : V.obj) :=
  ∀ x v, V.atPair p x v → ∃ y, readsBefore V F x v y ∧ observedAt V F x y

theorem accepts_in (m : V.mem p F) : accepts V F p := by
  intro x v h
  obtain ⟨Q,d⟩ := cut_exists V F x
  have z := (readsBefore.only (v := v) d).mpr rfl
  exact ⟨_,z,p,v,m,h,z⟩

theorem accepts_iff (sys : System V P L T D₀ φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (k : Visible e G₀ G) (m : V.mem p P) :
    accepts E G₀ (e.j p) ↔ p ∈ G := by
  refine ⟨?_,fun b => accepts_in ((visible_read _ k _).mpr b)⟩
  intro a
  apply (transitions sys (Cross.graph _) g m).mpr
  intro i r x y l n z
  obtain ⟨_,_,b₀,v⟩ := sys.iter.supports p m
  have i₀ := b₀ _ ((v _).mp r)
  obtain ⟨Q,c⟩ := cut_exists V P i
  obtain ⟨R,d⟩ := cut_exists V P (V.succ i)
  obtain ⟨s,_,_,_,_,h⟩ := mount sys i₀ c d
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_⟩ := h.evaluated g W
  obtain ⟨j,_,u,t⟩ := observed_stage s g W tab k
  have y₀ := (sys.iter.projections.restrict _ (next_coord i₀) _ _ m n).1
  have p₀ : V.mem y R := (d _).mpr ⟨y₀,prefix_early n⟩
  have e₀ : V.sub i (V.succ i) := fun _ b => (V.mem_succ _ _).mpr (.inl b)
  have v₀ := (Bank13B2.shorten n e₀).mpr l
  refine ((s.successor_test g W tab p₀ v₀).mpr ⟨⟨z,(c _).mpr ⟨g.valid _ z,prefix_early l⟩⟩,?_⟩).1
  intro w b
  obtain ⟨z',r',s'⟩ := a _ _ ((e.graph _ _ _).mpr ((restrict_pair n _ _).mp b).1)
  obtain ⟨z'',v',q'⟩ := (t _).mp s'
  exact j.inj _ _ (q'.trans ((u _ _).mp r').symm) ▸ v'

end IU13B2.Dyadic.InternalTree.Loom

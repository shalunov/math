import RelayInnerValues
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

theorem evaluation_in_hull (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H)
    (u : V.mem U H) (t : V.isTrans U) (F : V.obj) :
    ∃ R, V.mem R H ∧ ∃ g, V.mem g H ∧ Read.Evaluation V U F R g := by
  obtain ⟨_,g,m⟩ := Read.evaluate t F
  have l := evaluation_inside p k u m
  obtain ⟨R,r,q⟩ := k _ _ _ u m.map l
  exact ⟨_,r,g,holds_maps h p k u m.map l,t,
    ⟨m.map.1,fun _ i => ⟨q _ i,(m.map.2 _ i).2⟩⟩,m.rule⟩

def readRule (V : ZFCModel.{0}) (U F R g : V.obj) :=
  V.Map g U R ∧ ∀ x, V.mem x U → ∀ y, V.mem y R → V.atPair g x y →
    (∀ v, V.mem v y → ∃ i, V.mem i U ∧ Read.Live V F x i ∧ V.atPair g i v) ∧
    ∀ i, V.mem i U → Read.Live V F x i → ∀ v, V.mem v R → V.atPair g i v → V.mem v y

theorem readRule_iff (t : V.isTrans U) :
    readRule V U F R g ↔ Read.Evaluation V U F R g := by
  constructor
  · rintro ⟨m,l⟩
    refine ⟨t,m,?_⟩
    intro x h v
    obtain ⟨d,b⟩ := m.2 _ h
    obtain ⟨u,y⟩ := l _ h _ d b
    constructor
    · intro i
      obtain ⟨_,_,r,w⟩ := u _ i
      exact ⟨_,r,map_at m w⟩
    rintro ⟨i,r,rfl⟩
    have a := Read.stays t h r
    exact y _ a r _ (m.2 _ a).1 (m.2 _ a).2
  intro m
  refine ⟨m.map,?_⟩
  intro x a y _ d
  rw [←map_at m.map d]
  constructor
  · intro z h
    obtain ⟨i,r,rfl⟩ := (m.rule _ a _).mp h
    have b := Read.stays t a r
    exact ⟨i,b,r,(m.map.2 _ b).2⟩
  intro i _ r v _ z
  exact (m.rule _ a _).mpr ⟨_,r,map_at m.map z⟩

theorem ciLive (F x y : Nat) : codesIn (fun V _ r => Read.Live V (r F) (r x) (r y)) :=
  ciBex F (ciEntry (x+1) (y+1) 0)

theorem ciReadRule (U F R g : Nat) : codesIn (fun V _ r =>
    readRule V (r U) (r F) (r R) (r g)) :=
  ciAnd (ciMap g U R) (ciBall U (ciBall (R+1) (ciImp (ciEntry (g+2) 1 0)
    (ciAnd (ciBall 0 (ciBex (U+3) (ciAnd (ciLive (F+4) 3 0) (ciEntry (g+4) 0 1))))
      (ciBall (U+2) (ciImp (ciLive (F+3) 2 0) (ciBall (R+3)
        (ciImp (ciEntry (g+4) 1 0) (ciMem 0 2)))))))))

end IU13B2.Dyadic.InternalTree.Loom

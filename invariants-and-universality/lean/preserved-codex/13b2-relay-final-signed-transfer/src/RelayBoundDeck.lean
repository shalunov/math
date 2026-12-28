import RelayBoundTape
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

theorem ciPairRow (π z k i j : Nat) :
    codesIn (fun V _ r => pairRow V (r π) (r z) (r k) (r i) (r j)) := by
  apply ciChange (ciSome (ciAnd (ciAddr (π+1) (i+1) (j+1) 0) (ciDataBit (π+1) (z+1) (k+1) 0)))
  intro V H h r m
  exact ⟨fun ⟨n,_,v⟩ => ⟨n,v⟩,fun ⟨n,v⟩ => ⟨n,addr_inside h (m π) v.1,v⟩⟩

theorem ciMatrix (o π z k L : Nat) : codesIn (fun V _ r =>
    V.Rel (r o) (r o) (r L) (pairRow V (r π) (r z) (r k))) := by
  apply ciChange (ciAnd (ciGraph o o L) (ciBall o (ciBall (o+1) (ciIff (ciEntry (L+2) 1 0) (ciPairRow (π+2) (z+2) (k+2) 1 0)))))
  exact fun _ _ _ _ _ => and_congr Iff.rfl
    ⟨fun f i j s => f i s j,fun f i s j => f i j s⟩

theorem ciDeck (o π z a b c L K i : Nat) : codesIn (fun V _ r =>
    deck V (r o) (r π) (r z) (r a) (r b) (r c) (r L) (r K) (r i)) :=
  (ciAnd (ciMatrix o π z a L) (ciAnd (ciMatrix o π z b K) (ciAnd (ciMem i o) (ciBall o (ciIff (ciDataBit (π+1) (z+1) (c+1) 0) (ciEq 0 (i+1)))))))

theorem ciFullSettle (o L K t F : Nat) : codesIn (fun V _ r =>
    Settled V (r o) (r L) (r K) (r t) (r o) (r F)) := by
  apply ciChange (ciBall o (ciIff (ciMem 0 (F+1)) (ciDark (o+1) (L+1) (K+1) (t+1) (F+1) 0)))
  exact fun _ _ _ _ _ => ⟨fun z => ⟨⟨fun _ i => i,fun _ _ _ i _ => i⟩,z⟩,fun z => z.2⟩

def splitTape (V : ZFCModel.{0}) (π a b x y t : V.obj) :=
  ∀ n, V.mem n t ↔ (∃ i, V.mem i x ∧ Address V π a i n) ∨ ∃ i, V.mem i y ∧ Address V π b i n

theorem ciSplitTape (π a b x y t : Nat) : codesIn (fun V _ r =>
    splitTape V (r π) (r a) (r b) (r x) (r y) (r t)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (t+1)) (ciOr (ciBex (x+1) (ciAddr (π+2) (a+2) 0 1)) (ciBex (y+1) (ciAddr (π+2) (b+2) 0 1)))))
  intro V H h r m
  constructor
  · intro l n
    refine ⟨fun z => (l _ (h _ (m t) _ z)).mp z,fun z => (l n ?_).mpr z⟩
    rcases z with ⟨_,_,d⟩|⟨_,_,d⟩ <;> exact addr_inside h (m π) d
  exact fun l n _ => l n

end IU13B2.Dyadic.InternalTree.Loom

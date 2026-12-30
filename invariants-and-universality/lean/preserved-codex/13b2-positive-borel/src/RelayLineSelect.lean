import RelayLineSigma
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

theorem noSplit.partitionOn (h : noSplit V S f U X) (s : basedSigma V B₀ S) (Y : V.obj) :
    ∃ B, V.sub B U ∧ noSplit V S f B X ∧ (V.sub B Y ∨ ∀ x, V.mem x B → ¬V.mem x Y) := by
  obtain ⟨_,r⟩ := V.relate V.omega U (push V.empty (V.env Y))
    (fun z => z 0 = z 2 ↔ V.mem (z 1) (z 3)) (by int16410)
  change V.Rel V.omega U _ (fun n x => n = V.empty ↔ V.mem x Y) at r
  obtain ⟨j,B,_,a,p,q⟩ := h.chooseOn s r (by
    intro x _
    by_cases b : V.mem x Y
    · exact ⟨_,V.laws.infinity.1.1,iff_of_true rfl b⟩
    exact ⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,iff_of_false (Ne.symm (zero_ne_one V)) b⟩)
  refine ⟨_,p,a,?_⟩
  by_cases b : j = V.empty
  · exact .inl (fun _ t => (q _ t).mp b)
  exact .inr (fun _ t w => b ((q _ t).mpr w))

theorem noSplit.verdictOn (h : noSplit V S f U X) (s : basedSigma V B₀ S)
    (c : Circuit V V.omega L R g) (a : V.sub U (C V)) (m : V.mem n V.omega) (K : V.obj) :
    ∃ B, V.sub B U ∧ noSplit V S f B X ∧ decidedAt V V.omega L K n B := by
  obtain ⟨Y,y⟩ := V.cut U (push V.omega (push L (push K (V.env n))))
    (fun s => Lit V (s 1) (s 2) (s 3) (s 0) (s 4)) (by apply dLit)
  obtain ⟨D,w,d,l⟩ := h.partitionOn s Y
  rcases l with t|t
  · exact ⟨D,w,d,.inl fun _ u => ((y _).mp (t _ u)).2⟩
  obtain ⟨Q,q⟩ := V.cut D (push K (V.env n))
    (fun z => ∃ j, V.mem j (z 0) ∧ V.atPair (z 1) (z 2) j) (by int16410)
  change ∀ x, V.mem x Q ↔ V.mem x D ∧ ∃ j, V.mem j x ∧ V.atPair K n j at q
  obtain ⟨B,b,e,j⟩ := d.partitionOn s Q
  have e₀ : V.sub B U := fun _ u => w _ (b _ u)
  rcases j with j|j
  · obtain ⟨_,r⟩ := V.relate V.omega B (push K (V.env n))
      (fun z => V.atPair (z 2) (z 3) (z 0) ∧ V.mem (z 0) (z 1)) (by int16410)
    change V.Rel V.omega B _ (fun i x => V.atPair K n i ∧ V.mem i x) at r
    obtain ⟨_,T,v,l,o,p⟩ := e.chooseOn s r (by
      intro x i
      obtain ⟨k,r₀,r₁⟩ := ((q x).mp (j _ i)).2
      exact ⟨_,(V.laws.power_spec _ _).mp (a _ (e₀ _ i)) _ r₀,r₁,r₀⟩)
    obtain ⟨_,t₀⟩ := l.nonemptyOn s
    exact ⟨_,fun _ i => e₀ _ (o _ i),l,.inr (.inl ⟨_,v,(p _ t₀).1,fun _ i => (p _ i).2⟩)⟩
  obtain ⟨_,r⟩ := V.relate V.omega B (push V.omega (push L (push K (V.env n))))
    (fun z => V.atPair (z 3) (z 5) (z 0) ∧ Lit V (z 2) (z 3) (z 4) (z 1) (z 0))
    (by unfold Lit Settled Downward Dark; int16410)
  change V.Rel V.omega B _ (fun i x => V.atPair L n i ∧ Lit V V.omega L K x i) at r
  obtain ⟨_,T,v,l,o,p⟩ := e.chooseOn s r (by
    intro x i
    by_contra g₀
    apply t _ (b _ i)
    exact (y _).mpr ⟨e₀ _ i,(lit_dark c m K x).mpr
      ⟨fun r₀ => j _ i ((q _).mpr ⟨b _ i,r₀⟩),g₀⟩⟩)
  obtain ⟨_,t₀⟩ := l.nonemptyOn s
  exact ⟨_,fun _ i => e₀ _ (o _ i),l,.inr (.inr ⟨_,v,(p _ t₀).1,fun _ i => (p _ i).2⟩)⟩

theorem noSplit.fixOn (h : noSplit V S f U X) (s : basedSigma V B₀ S)
    (c : Circuit V V.omega L R g) (a : V.sub U (C V)) (m : V.mem n V.omega) (K : V.obj) :
    ∃ B, noSplit V S f B X ∧ fixRow V V.omega L K n U B := by
  obtain ⟨D,d⟩ := V.cut U (V.env n) (fun z => V.mem (z 1) (z 0)) (by int16410)
  obtain ⟨Y,u,v,w⟩ := h.partitionOn s D
  obtain ⟨B,b,z,r⟩ := v.verdictOn s c (fun _ i => a _ (u _ i)) m K
  refine ⟨B,z,fun _ i => u _ (b _ i),r,?_⟩
  intro x y i j
  rcases w with t|t
  · exact iff_of_true ((d _).mp (t _ (b _ i))).2 ((d _).mp (t _ (b _ j))).2
  exact iff_of_false (fun p => t _ (b _ i) ((d _).mpr ⟨u _ (b _ i),p⟩))
    (fun p => t _ (b _ j) ((d _).mpr ⟨u _ (b _ j),p⟩))

end IU13B2.Dyadic.InternalTree.Loom

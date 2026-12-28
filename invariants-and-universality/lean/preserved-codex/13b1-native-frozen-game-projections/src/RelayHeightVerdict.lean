import RelayHeightThinning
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

theorem highAt.decide (h : highAt V V.omega V.omegaOne π A i) (Y : V.obj) :
    ∃ B, V.sub B A ∧ (V.sub B Y ∨ ∀ x, V.mem x B → ¬V.mem x Y) ∧
      highAt V V.omega V.omegaOne π B i := by
  obtain ⟨R,d⟩ := V.relate V.omega A (push V.empty (V.env Y))
    (fun s => s 0 = s 2 ↔ V.mem (s 1) (s 3)) (by int16410)
  change V.Rel V.omega A R (fun j x => j = V.empty ↔ V.mem x Y) at d
  obtain ⟨j,B,_,s,p,k⟩ := h.thin d (by
    intro x _
    by_cases a : V.mem x Y
    · exact ⟨_,V.laws.infinity.1.1,iff_of_true rfl a⟩
    exact ⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,iff_of_false (Ne.symm (zero_ne_one V)) a⟩)
  refine ⟨_,s,?_,k⟩
  by_cases a : j = V.empty
  · exact .inl fun _ m => (p _ m).mp a
  exact .inr fun _ m t => a ((p _ m).mpr t)

theorem lit_dark (c : Circuit V V.omega L R f) (b : V.mem i V.omega) (K x : V.obj) :
    Lit V V.omega L K x i ↔ (¬∃ n, V.mem n x ∧ V.atPair K i n) ∧
      ¬∃ j, V.mem j V.omega ∧ V.atPair L i j ∧ Lit V V.omega L K x j := by
  obtain ⟨F,q,v⟩ := solved c K x
  refine ((settled_iff c q b).symm.trans (q.2 _ b)).trans ?_
  refine and_congr_right fun _ => not_congr (exists_congr fun j =>
    and_congr_right fun k => and_congr_right fun _ => ?_)
  exact (v _).trans (and_iff_right k)

def decidedAt (V : ZFCModel.{0}) (o L K n B : V.obj) :=
  (∀ x, V.mem x B → Lit V o L K x n) ∨
  (∃ j, V.mem j o ∧ V.atPair K n j ∧ ∀ x, V.mem x B → V.mem j x) ∨
  ∃ j, V.mem j o ∧ V.atPair L n j ∧ ∀ x, V.mem x B → Lit V o L K x j

theorem highAt.decide_lit (h : highAt V V.omega V.omegaOne π A i)
    (c : Circuit V V.omega L R f) (s : V.sub A (C V)) (m : V.mem n V.omega) (K : V.obj) :
    ∃ B, V.sub B A ∧ decidedAt V V.omega L K n B ∧ highAt V V.omega V.omegaOne π B i := by
  obtain ⟨Y,y⟩ := V.cut A (push V.omega (push L (push K (V.env n))))
    (fun s => Lit V (s 1) (s 2) (s 3) (s 0) (s 4)) (by apply dLit)
  obtain ⟨D,w,l,d⟩ := h.decide Y
  rcases l with t|t
  · exact ⟨D,w,.inl fun _ u => ((y _).mp (t _ u)).2,d⟩
  obtain ⟨T,r⟩ := V.relate V.omega D (push V.omega (push L (push K (V.env n))))
    (fun a => (V.atPair (a 4) (a 5) (a 0) ∧ V.mem (a 0) (a 1)) ∨
      V.atPair (a 3) (a 5) (a 0) ∧ Lit V (a 2) (a 3) (a 4) (a 1) (a 0))
    (by unfold Lit Settled Downward Dark; int16410)
  change V.Rel V.omega D T (fun j x => (V.atPair K n j ∧ V.mem j x) ∨
    V.atPair L n j ∧ Lit V V.omega L K x j) at r
  obtain ⟨j,B,j₀,b,a,k⟩ := d.thin r (by
    intro x u
    have no : ¬Lit V V.omega L K x n := fun v => t x u ((y x).mpr ⟨w _ u,v⟩)
    rw [lit_dark c m] at no
    by_cases v : ∃ j, V.mem j x ∧ V.atPair K n j
    · obtain ⟨j,p,q⟩ := v
      exact ⟨_,(V.laws.power_spec _ _).mp (s _ (w _ u)) _ p,.inl ⟨q,p⟩⟩
    obtain ⟨j,p,q,g⟩ := Classical.byContradiction fun l => no ⟨v,l⟩
    exact ⟨_,p,.inr ⟨q,g⟩⟩)
  obtain ⟨X,z⟩ := V.cut B (push K (push n (V.env j)))
    (fun a => V.atPair (a 1) (a 2) (a 3) ∧ V.mem (a 3) (a 0)) (by int16410)
  obtain ⟨U,u,e,v⟩ := k.decide X
  refine ⟨U,fun _ g => w _ (b _ (u _ g)),.inr ?_,v⟩
  obtain ⟨_,x,_,_,m₁,_⟩ := v _ (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
  rcases e with e|e
  · exact .inl ⟨_,j₀,((z _).mp (e _ m₁)).2.1,fun _ g => ((z _).mp (e _ g)).2.2⟩
  have right (x) (q : V.mem x U) := (a x (u _ q)).resolve_left fun l => e x q ((z x).mpr ⟨u _ q,l⟩)
  exact .inr ⟨_,j₀,(right _ m₁).1,fun _ g => (right _ g).2⟩

end IU13B2.Dyadic.InternalTree.Loom

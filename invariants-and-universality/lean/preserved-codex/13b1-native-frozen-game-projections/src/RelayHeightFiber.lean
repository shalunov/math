import RelayHeightEqual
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

theorem ordinalSamples.bound_if (p : ordinalSamples V π f) (d : Grid V π)
    {P : V.obj → Prop} (h : Event V (fun x => P x ∧ relationWF V V.omega π x)) :
    ∃ α, V.mem α V.omegaOne ∧
      ∀ b, V.mem b V.omegaOne → V.mem α b → ¬P (V.app f b) := by
  obtain ⟨B,k,l⟩ := h
  obtain ⟨α,v,r⟩ := p.bound d k (fun _ t => ((l _ (k.1 _ t)).mp t).2)
  exact ⟨α,v,fun _ i e m => r _ i e ((l _ (p.1.2 _ i).1).mpr ⟨m,(p.2 _ i).1⟩)⟩

theorem hardPair.roster (h : hardPair V π A u v β) (e : vertical V A)
    (p : ordinalSamples V π f) (d : Grid V π) :
    ∃ Y, V.sub Y (C V) ∧ V.AtMost V.omegaOne Y ∧
      ∀ y, V.mem y Y ↔ V.mem y (C V) ∧
        ∃ b, V.mem b V.omegaOne ∧ V.app u (V.app f b) = y := by
  obtain ⟨Y,j⟩ := V.cut (C V) (push V.omegaOne (push f (V.env u)))
    (fun s => ∃ b x, V.mem b (s 1) ∧ V.atPair (s 2) b x ∧ V.atPair (s 3) x (s 0)) (by int16410)
  change ∀ y, V.mem y Y ↔ V.mem y (C V) ∧ ∃ b x, V.mem b V.omegaOne ∧ V.atPair f b x ∧
    V.atPair u x y at j
  have s : V.sub Y (C V) := fun _ a => ((j _).mp a).1
  have image (y) : V.mem y Y ↔ V.mem y (C V) ∧
      ∃ b, V.mem b V.omegaOne ∧ V.app u (V.app f b) = y := by
    refine (j y).trans (and_congr_right fun _ => ⟨?_,?_⟩)
    · rintro ⟨b,_,i,t,z⟩
      exact ⟨_,i,by rw [map_at p.1 t,map_at h.1.1 z]⟩
    rintro ⟨b,i,rfl⟩
    exact ⟨b,_,i,(p.1.2 _ i).2,(h.1.1.2 _ (p.1.2 _ i).1).2⟩
  refine ⟨Y,s,?_,image⟩
  obtain ⟨_,o,t⟩ := V.laws.choice Y
  rcases ord_compare o V.laws.omegaOne_spec.1.1 with k|k
  · exact trans (sub_bound k) (sym_bound t)
  obtain ⟨l,m,z⟩ := trans (small_of_equinum t) (below_one k)
  obtain ⟨R,r⟩ := V.relate V.omega V.omegaOne (push f (push u (V.env l)))
    (fun s => ∃ x y, V.atPair (s 2) (s 1) x ∧ V.atPair (s 3) x y ∧ V.atPair (s 4) y (s 0))
    (by int16410)
  change V.Rel V.omega V.omegaOne R (fun n b => ∃ x y, V.atPair f b x ∧ V.atPair u x y ∧
    V.atPair l y n) at r
  have hit (b) (i : V.mem b V.omegaOne) : V.mem (V.app u (V.app f b)) Y :=
    (image _).mpr ⟨(h.1.1.2 _ (p.1.2 _ i).1).1,b,i,rfl⟩
  obtain ⟨n,n₀,g⟩ := Rise.frequent (R := R) ⟨r.1,fun _ _ _ _ => Iff.rfl⟩ (by
    intro a i
    obtain ⟨b,j,w⟩ := ZFCModel.larger (one_inf V) i
    obtain ⟨b₁,b₂⟩ := m.2 _ (hit _ j)
    exact ⟨_,_,b₁,j,w,(r.2 _ _ b₁ j).mpr ⟨_,_,(p.1.2 _ j).2,(h.1.1.2 _ (p.1.2 _ j).1).2,b₂⟩⟩)
  have eq (b) (i : V.mem b V.omegaOne) (t : V.atPair R n b) :
      V.app l (V.app u (V.app f b)) = n := by
    obtain ⟨_,_,p₀,q₀,r₀⟩ := (r.2 _ _ n₀ i).mp t
    rw [map_at p.1 p₀,map_at h.1.1 q₀,map_at m r₀]
  obtain ⟨j,a,_,c⟩ := g _ V.laws.omegaOne_spec.2.1
  obtain ⟨α,i,q⟩ := p.bound_if d (h.fiber e (s _ (hit _ a)))
  obtain ⟨b,b₀,b₁,b₂⟩ := g _ i
  exact (q b b₀ b₁ (z _ _ (hit _ b₀) (hit _ a) ((eq _ b₀ b₂).trans (eq _ a c).symm))).elim

end IU13B2.Dyadic.InternalTree.Loom

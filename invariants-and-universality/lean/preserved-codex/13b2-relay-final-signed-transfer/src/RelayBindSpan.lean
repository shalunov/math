import RelayBindLimit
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


theorem moves_refl (it : Iteration V P L T D₀) :
    movesUntil V Ω P L U B R Z S i i := by
  intro A X C Y k c d y b N F t
  obtain rfl := cut_unique k d
  obtain rfl := cut_unique c y
  obtain ⟨m,n⟩ := (c _).mp t.1
  exact ⟨b,N,earlier_prefix it m n,t,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem movesUntil.compose (it : Iteration V P L T D₀)
    (j₀ : V.mem j V.omegaTwo) (l : V.sub i j)
    (a : movesUntil V Ω P L U B R Z S i j) (r : movesUntil V Ω P L U B R Z S j k) :
    movesUntil V Ω P L U B R Z S i k := by
  intro A X C Y d x c y b N F t
  obtain ⟨E,u⟩ := cut_exists V B j
  obtain ⟨W,w⟩ := cut_exists V P j
  obtain ⟨q,K,m,z,h⟩ := a A X E W d x u w b N F t
  obtain ⟨p,H,n,v,e⟩ := r E W C Y u w c y q K F z
  refine ⟨p,H,prefix_trans l n m,v,?_⟩
  intro o G g f s s₀
  have i₀ := ((y _).mp v.1).1
  have q' := g.weaker _ f _ ⟨i₀,((w _).mp z.1).1,(it.projections.restrict _ j₀ _ _ i₀ n).2.1⟩
  exact (e o G g f _ (cut_inside d u l _ s₀)).trans (h o G g q' _ s₀)

def eachStep (V : ZFCModel.{0}) (P L U B R Z S J : V.obj) :=
  ∀ i, V.mem i J → movesUntil V V.omega P L U B R Z S i (V.succ i)

theorem Serviced.toCut [Countable V.obj] (h : Serviced V U J B R) (n : Count V U)
    (it : Iteration V P L T D₀) (j₀ : V.mem J V.omegaTwo)
    (e : eachStep V P L U B R Z S J)
    (k : V.mem δ J ∨ δ = J) (w : travels V V.omega P L U B R Z S δ)
    (i₀ : V.mem i V.omegaTwo) (s : V.sub i δ) : movesUntil V V.omega P L U B R Z S i δ := by
  have o := V.laws.omegaTwo_spec.1.1
  have p : V.sub δ J := k.elim (fun x => o.2.1 _ j₀ _ x) (fun b => by rw [b]; exact refl _)
  have m : V.mem δ V.omegaTwo := k.elim (o.1 _ j₀ _) (fun b => b.symm ▸ j₀)
  have a := ord_mem o m
  have f := o.1 _ m
  rcases o.2.2 _ _ i₀ m with rfl|v|v
  · exact moves_refl it
  · rcases split_ord a f with lim|⟨t,z,rfl⟩
    · exact h.limit n it a p f k lim w v
    have l : V.sub i t := ((V.mem_succ _ _).mp v).elim
      (o.2.1 _ (f _ z) _) (fun g => g ▸ refl _)
    exact (w i t v z l).compose it (f _ z) l (e _ (p _ z))
  exact (not_self (s _ v)).elim

end IU13B2.Dyadic.InternalTree.Loom

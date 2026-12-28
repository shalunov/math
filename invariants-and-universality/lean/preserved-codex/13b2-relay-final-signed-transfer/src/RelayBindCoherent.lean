import RelayBindLinks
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


theorem GateRoute.single (r : GateRoute V P L U B R Z S δ π g)
    (p : cell V g n i b N F) (u : cell V g n j q K H) :
    i = j ∧ b = q ∧ N = K ∧ F = H := by
  obtain ⟨_,m⟩ := r.data
  obtain ⟨x,c,d⟩ := p
  obtain ⟨y,z,t⟩ := u
  have eq := (map_at m c).symm.trans (map_at m z)
  subst y
  exact (tuple_unique d t).2

theorem GateRoute.coherent [Countable V.obj] (r : GateRoute V P L U B R Z S δ π g)
    (it : Iteration V P L T D₀) (h : OrderOn V B R) (sub : V.sub δ V.omegaTwo)
    (n₀ : V.mem n V.omega) (m₀ : V.mem m V.omega) (le : V.sub n m)
    (p : cell V g n i b N F) (t : cell V g m j q K H) :
    gateStep V P L B R i b N F j q K H := by
  have x := r.sound _ _ _ _ _ n₀ p
  have a : ∀ y, V.mem y V.omega → V.mem n y →
      ∃ j q K H, cell V g y j q K H ∧ gateStep V P L B R i b N F j q K H := by
    refine V.induct (push n (push g (push P (push L (push B (push R (push i (push b (push N (V.env F))))))))))
      (fun s => V.mem (s 1) (s 0) → ∃ j q K H, cell V (s 2) (s 0) j q K H ∧
        gateStep V (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) j q K H)
      (by repeat first | apply dGateStep | apply dCell | apply ZFCModel.D.imp | apply ZFCModel.D.atom |
                         apply ZFCModel.D.some | apply ZFCModel.D.both)
      (fun l => (V.laws.empty_spec _ l).elim) ?_
    intro y y₀ ih l
    have v : ∃ j q K H, cell V g y j q K H ∧ gateStep V P L B R i b N F j q K H := by
      rcases (V.mem_succ _ _).mp l with e|e
      · exact ih e
      change n = y at e
      rw [← e]
      exact ⟨_,_,_,_,p,x.same it h⟩
    obtain ⟨_,_,_,_,j₀,d⟩ := v
    obtain ⟨_,_,_,_,l₀,e,_⟩ := r.move _ _ _ _ _ y₀ j₀
    have u := r.sound _ _ _ _ _ y₀ j₀
    exact ⟨_,_,_,_,l₀,gateStep.compose it h (sub _ u.1) x u
      (r.sound _ _ _ _ _ (V.laws.infinity.1.2 _ y₀) l₀) d e⟩
  rcases V.omega_ord.2.2 _ _ n₀ m₀ with rfl|k|k
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := r.single p t
    exact x.same it h
  · obtain ⟨_,_,_,_,u,d⟩ := a _ m₀ k
    obtain ⟨rfl,rfl,rfl,rfl⟩ := r.single u t
    exact d
  exact (not_self (le _ k)).elim

end IU13B2.Dyadic.InternalTree.Loom

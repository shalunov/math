import RelayPickAlong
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


def fullRequest (V : ZFCModel.{0}) (Ω U B R Z S j A C N K F : V.obj) (G : Set V.obj) :=
  nowAt V Ω U B R Z S j C K F G ∧ agrees V A N K G

theorem request_event (V : ZFCModel.{0}) (Ω U B R Z S j A C N K F : Nat) :
    eventCode V (fun G s => fullRequest V (s Ω) (s U) (s B) (s R) (s Z) (s S) (s j)
      (s A) (s C) (s N) (s K) (s F) G) :=
  event_and (event_now V Ω U B R Z S j C K F) (event_agree V A N K)

theorem fullRequest.stamp (o : OrderOn V P L)
    (y : Generic (internalOrder o) G) (r : fullRequest V Ω U B R Z S j A C₀ N K F G) :
    ∃ p ∈ G, necessary V P L p (fullRequest V Ω U B R Z S j A C₀ N K F) := by
  let s := push Ω (push U (push B (push R (push Z (push S (push j
    (push A (push C₀ (push N (push K (V.env F)))))))))))
  obtain ⟨_,_,v⟩ := request_event V 0 1 2 3 4 5 6 7 8 9 10 11
  have w := (v P L o s).2
  obtain ⟨p,t,m⟩ := (w G y).mp r
  exact ⟨p,t,fun _ _ k' l => (w _ k').mpr ⟨p,l,m⟩⟩

theorem quickRead.short (a : quickRead V P S J) (it : Iteration V P L T D₀)
    (h : Generic (internalOrder it.orderOn) G) (c : Cut V P j Y)
    (j₀ : V.mem j V.omegaTwo) (s : V.sub j J)
    (m : V.mem i j) (n₀ : V.mem n V.omega) :
    observedBits V S G i n ↔ observedBits V S (segment V G Y) i n := by
  refine ⟨?_,fun ⟨_,x,_,y,z⟩ => ⟨_,x.1,_,y.1,z⟩⟩
  rintro ⟨p,x,q,y,z⟩
  have w := h.valid _ x
  have w' := h.valid _ y
  obtain ⟨l,b⟩ := a i (s _ m) n n₀ p w q w' z
  obtain ⟨r,t⟩ := prefix_exists V p (V.succ i)
  obtain ⟨r₀,e,_⟩ := it.projections.restrict _ (next_coord
    (V.laws.omegaTwo_spec.1.1.1 _ j₀ _ m)) _ _ w t
  have o := (ord_mem V.laws.omegaTwo_spec.1.1 j₀).1 _ m
  have u : early V r j := by
    intro u v
    rcases (V.mem_succ _ _).mp (prefix_early t u v) with f|rfl
    · exact o _ f
    exact m
  exact ⟨r,⟨h.weaker _ x _ ⟨w,r₀,e⟩,(c _).mpr ⟨r₀,u⟩⟩,
    q,⟨y,(c _).mpr ⟨w',fun _ k => o _ (l _ k)⟩⟩,b _ r₀ t⟩

end IU13B2.Dyadic.InternalTree.Loom

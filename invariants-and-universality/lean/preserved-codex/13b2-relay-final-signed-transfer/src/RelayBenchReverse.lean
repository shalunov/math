import RelayBenchActual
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

theorem readPoints.recover (a : Read.Evaluation E (e.j H) G₀ T₂ L₂)
    (v : Visible e G₀ I) (t : V.isTrans H) (j : V.mem C₀ H)
    (h : readPoints E Y₂ E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j k)
      G₀ (e.j H) T₂ L₂) (f : Fiber V i C₀ I p u) :
    validAll E Y₂ E.omega E.empty (localRead e G₀ u) ∧
    (∀ n, V.mem n V.omega → (MarkStem E (e.j k) (localRead e G₀ u) (e.j n) ↔
      shines V A C₀ R Z i n p I)) ∧
    ∀ q z, Fiber V i C₀ I q z →
      compatibleHere E Y₂ E.omega E.empty (localRead e G₀ u) (localRead e G₀ z) →
      Bank13B2.common V C₀ R p q := by
  have w := in_transitive_fiber t j f
  have d := readAtEntry a w
  obtain ⟨r,s,b⟩ := h _ ((e.mem _ _).mpr f.1) _ ((e.mem _ _).mpr w)
    _ d.1 d.2 ((fiber_image v).mpr f)
  refine ⟨r,fun _ m => (s _ ((digit e _).mpr ⟨_,m,rfl⟩)).trans (shine_image v),?_⟩
  intro q z l y
  have x := in_transitive_fiber t j l
  have o := readAtEntry a x
  exact (common_image e).mp (b _ ((e.mem _ _).mpr l.1) _ ((e.mem _ _).mpr x) _ o.1 o.2
    ((fiber_image v).mpr l) y)

theorem readBench.recover (v : Visible e G₀ I) (t : V.isTrans H) (j : V.mem C₀ H)
    (u : ∀ p, V.mem p C₀ → ∀ x, Bank13B2.Prefix V p i x → V.mem x H)
    (w : readBench E Y₂ E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j k)
      G₀ (e.j H)) :
    fulfilled V H C₀ R i I E Y₂ (localRead e G₀) ∧
      beacon V H A C₀ R Z i k I E Y₂ e (localRead e G₀) := by
  obtain ⟨T',_,L',_,d,b,r,o⟩ := w
  have a := (readRule_iff (image_transitive e t)).mp d
  have c := fun {p y} (f : Fiber V i C₀ I p y) => b.recover a v t j f
  refine ⟨⟨fun _ _ f => (c f).1,fun _ _ _ _ f => (c f).2.2 _ _,?_⟩,?_,fun _ _ f => (c f).2.1⟩
  · intro D m l
    obtain ⟨N,n,k,y,_,z,q⟩ := r _ ((e.mem _ _).mpr m) (goal_dense e l)
    obtain ⟨_,e₀,rfl⟩ := (e.members _ _).mp n
    obtain rfl := (map_at a.map z).symm.trans (map_at a.map (readAtEntry a e₀).2)
    exact ⟨_,e₀,(local_sheet j t e₀ u).mp ((drawn_image e).mp k),q⟩
  obtain ⟨N,n,k,y,_,z,q⟩ := o
  obtain ⟨_,e₀,rfl⟩ := (e.members _ _).mp n
  obtain rfl := (map_at a.map z).symm.trans (map_at a.map (readAtEntry a e₀).2)
  exact ⟨_,e₀,(local_sheet j t e₀ u).mp ((drawn_image e).mp k),q⟩

end IU13B2.Dyadic.InternalTree.Loom

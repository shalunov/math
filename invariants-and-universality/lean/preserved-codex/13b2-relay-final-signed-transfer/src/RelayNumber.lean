import RelayNames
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

def injected (V : ZFCModel.{0}) (H o x : V.obj) :=
  ∃ f, V.mem f H ∧ V.Map f x o ∧ V.InjOn f x

theorem ciInjected (o x : Nat) : codesIn (fun V H r => injected V H (r o) (r x)) :=
  ciSome (ciInjection 0 (x+1) (o+1))

def numberedSets (V : ZFCModel.{0}) (H o _z : V.obj) :=
  injected V H o o ∧
  (∀ a, V.mem a H → ∀ b, V.mem b H → ∀ t, V.mem t H → injected V H o a →
    injected V H o b → (∀ z, V.mem z t → ∃ x y, V.mem x a ∧ V.mem y b ∧ z = V.ordered x y) →
    injected V H o t) ∧
  (∀ a, V.mem a H → ∀ t, V.mem t H → injected V H o a →
    (∀ s, V.mem s t → V.sub s a ∧ insideFinite V H o s) → injected V H o t) ∧
  (∀ a, V.mem a H → ∀ t, V.mem t H → injected V H o a → V.sub t a → injected V H o t) ∧
  ∀ a, V.mem a H → injected V H o a → (∃ i, V.mem i a) →
    ∃ w, V.mem w H ∧ V.Map w o a ∧ ∀ i, V.mem i a → ∃ j, V.mem j o ∧ V.atPair w j i

theorem ciNonempty (a : Nat) : codesIn (fun V _ r => ∃ i, V.mem i (r a)) := by
  apply ciChange (ciSome (ciMem 0 (a+1)))
  intro V H h r k
  exact ⟨fun ⟨_,_,i⟩ => ⟨_,i⟩,fun ⟨_,i⟩ => ⟨_,h _ (k a) _ i,i⟩⟩

theorem ciNumbered : portableLaw numberedSets :=
  (ciAnd (ciInjected 0 0) (ciAnd (ciAll (ciAll (ciAll (ciImp (ciInjected (0+3) 2) (ciImp
      (ciInjected (0+3) 1) (ciImp (ciGraph 2 1 0) (ciInjected (0+3) 0))))))) (ciAnd (ciAll (ciAll
      (ciImp (ciInjected (0+2) 1) (ciImp (ciBall 0 (ciAnd (ciSub 0 2) (ciFinite (0+3) 0)))
      (ciInjected (0+2) 0))))) (ciAnd (ciAll (ciAll (ciImp (ciInjected (0+2) 1) (ciImp (ciSub 0 1)
      (ciInjected (0+2) 0))))) (ciAll (ciImp (ciInjected (0+1) 0) (ciImp (ciNonempty 0) (ciSome
      (ciAnd (ciMap 0 (0+2) 1) (ciBall 1 (ciBex (0+3) (ciEntry 2 0 1))))))))))))

theorem count_injected (h : SetAlgebra V H) (p : allSubsets V H)
    (k : holdsImages V H) (o : V.mem V.omega H) (a : V.mem A H) (m : Count V A) :
    injected V H V.omega A := by
  obtain ⟨f,g,i⟩ := m
  exact ⟨_,holds_maps h p k a g (fun _ b => h.trans _ o _ (g.2 _ b).1),g,i⟩

theorem ambient_numbered (h : SetAlgebra V H) (p : allSubsets V H)
    (k : holdsImages V H) (o : V.mem V.omega H) : numberedSets V H V.omega V.empty := by
  have c := fun {A} => @count_injected V A H h p k o
  have d : ∀ {A}, injected V H V.omega A → Count V A := fun ⟨_,_,g⟩ => ⟨_,g⟩
  refine ⟨c o (V.refl_bound _),?_,?_,fun _ _ _ t i s => c t (ZFCModel.trans (sub_bound s) (d i)),?_⟩
  · intro A _ B _ T t i j m
    obtain ⟨_,r⟩ := V.cartesian A B
    exact c t (ZFCModel.trans (sub_bound (fun _ n => (r _).mpr (m _ n))) (count_product r (d i) (d j)))
  · intro A _ T t i m
    exact c t (finite_subsets (d i) (fun _ n =>
      ⟨(m _ n).1,(ambient_finite h p o (h.trans _ t _ n)).mp (m _ n).2⟩))
  intro A a i n
  obtain ⟨_,g,j⟩ := onto_of_small (d i) n
  refine ⟨_,holds_maps h p k o g (fun _ b => h.trans _ a _ (g.2 _ b).1),g,?_⟩
  intro x y
  obtain ⟨_,b,rfl⟩ := j _ y
  exact ⟨_,b,(g.2 _ b).2⟩

end IU13B2.Dyadic.InternalTree.Loom

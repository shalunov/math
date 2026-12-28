import RelayPlacement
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

theorem ciOr {J K : LocalProperty} (i : codesIn J) (j : codesIn K) :
    codesIn (fun V H r => J V H r ∨ K V H r) := by
  apply ciChange (ciImp (ciNot i) j)
  intro V H _ r _
  exact ⟨fun u => Classical.or_iff_not_imp_left.mpr u,fun q n => q.resolve_left n⟩

theorem ciSucc (n m : Nat) : codesIn (fun V _ r => r m = V.succ (r n)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (m+1))
    (ciOr (ciMem 0 (n+1)) (ciEq 0 (n+1)))))
  intro V H h r i
  constructor
  · intro f
    apply V.laws.ext
    intro x
    rw [V.mem_succ]
    refine ⟨fun j => (f _ (h _ (i m) _ j)).mp j,fun g => (f _ ?_).mpr g⟩
    rcases g with g|g
    · exact h _ (i n) _ g
    exact g.symm ▸ i n
  intro l x _
  change V.mem x (r m) ↔ V.mem x (r n) ∨ x = r n
  rw [l,V.mem_succ]

def choices (V : ZFCModel.{0}) (H o z : V.obj) :=
  (∀ a, V.mem a H → ∀ e, V.mem e H →
    (∀ i, V.mem i a → ∃ j, V.mem j a ∧ V.atPair e i j) →
    ∃ f, V.mem f H ∧ V.Map f a a ∧
      ∀ i, V.mem i a → ∀ j, V.mem j a → V.atPair f i j → V.atPair e i j) ∧
  (∀ a, V.mem a H → ∀ f, V.mem f H → V.Map f a a → ∀ x, V.mem x a →
    ∃ b, V.mem b H ∧ V.Map b o a ∧ V.atPair b z x ∧
      ∀ n, V.mem n o → ∀ i, V.mem i a → ∀ j, V.mem j a →
        V.atPair b n i → V.atPair f i j → ∃ m, V.mem m o ∧ m = V.succ n ∧ V.atPair b m j)

theorem ciChoices : portableLaw choices :=
  ciAnd (ciAll (ciAll (ciImp (ciBall 1 (ciBex 2 (ciEntry 2 1 0)))
    (ciSome (ciAnd (ciMap 0 2 2)
      (ciBall 2 (ciBall 3 (ciImp (ciEntry 2 1 0) (ciEntry 3 1 0)))))))))
    (ciAll (ciAll (ciImp (ciMap 0 1 1) (ciBall 1 (ciSome
      (ciAnd (ciMap 0 4 3) (ciAnd (ciEntry 0 5 1)
        (ciBall 4 (ciBall 4 (ciBall 5 (ciImp (ciEntry 3 2 1) (ciImp (ciEntry 5 1 0)
          (ciBex 7 (ciAnd (ciSucc 3 0) (ciEntry 4 0 1)))))))))))))))

theorem ambient_choices (h : SetAlgebra V H) (p : allSubsets V H)
    (k : holdsImages V H) (o : V.mem V.omega H) : choices V H V.omega V.empty := by
  constructor
  · intro a m e _ r
    obtain ⟨_,d⟩ := V.relate a a (V.env e)
      (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    obtain ⟨_,g,w⟩ := select d r
    refine ⟨_,holds_maps h p k m g (fun _ t => h.trans _ m _ (g.2 _ t).1),g,?_⟩
    intro x j y _ i
    rw [←map_at g i]
    exact w _ j
  intro a m f _ g x n
  obtain ⟨b,w,i,d⟩ := V.iterate g n
  refine ⟨_,holds_maps h p k o w (fun _ t => h.trans _ m _ (w.2 _ t).1),w,i,?_⟩
  intro j l y _ z _ u v
  exact ⟨_,V.laws.infinity.1.2 _ l,rfl,d _ _ _ _ u v rfl⟩

end IU13B2.Dyadic.InternalTree.Loom

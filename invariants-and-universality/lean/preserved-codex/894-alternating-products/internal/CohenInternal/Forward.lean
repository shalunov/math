import CohenInternal.Budget
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Representation (indexed indexedD compile_op)

theorem drop_last (p : Op M) : ∃ d : Op M, ∀ B R,
    run d (graph (join B R)) = run p (graph B) := by
  obtain ⟨s,h⟩ := realize (test_bit (M:=M) ((ident.left.add ident.left).pair ident.right))
  obtain ⟨d,w⟩ := (test_comp p s ident).exists_op (F:=fun x => run p (run s x))
  refine ⟨d,fun B R => ?_⟩
  rw [w]
  apply congrArg (run p)
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,h,graph_pair,graph_spec,(join_spec _ _ _).1]

theorem extract_base (A : Real M) (n : N M) :
    ∃ d : Op M, ∀ T, run d (graph (bank A T n n)) = graph A := by
  let P := fun i => i ≤ n → ∃ e, ∀ T, Output e (bank A T n i) A
  have e (i) : P i := by
    apply D.ind (r:=P) _ _ _ i
    · let j := Num.norm (V.root M)
      apply D.imp (j.le (Num.const _))
      apply D.exN; apply D.all
      exact outputD (Num.norm (V.last (base M))).up
        (banksD A n (V.last (base M).up) j.up.up) (RV.const A)
    · intro _
      obtain ⟨e,u⟩ := output_iff.mp (TLe.refl A)
      exact ⟨e,fun _ => by rw [bank_zero];exact u⟩
    intro j ih b
    have l := Sle.mp b
    obtain ⟨c,t⟩ := ih (.inr l)
    obtain ⟨d,g⟩ := drop_last (indexed c)
    obtain ⟨z,v⟩ := compile_op d
    refine ⟨z,fun T => ?_⟩
    rw [Output,bank_next A T l,v,g]
    exact t _
  obtain ⟨i,h⟩ := e n (refl n)
  exact ⟨_,h⟩

/-- The positive operator does not test totality. Only enough output
from the two forward computations to witness a hit is needed. -/
theorem forward_program (p a : Op M) (e w : N M) :
    ∃ r, ∀ B A X Y, run a (graph B) = graph A → Output e B X → Output w B Y →
      ∀ j, Hits r (graph B) j ↔ OpenAt (atTest p A X) j Y := by
  obtain ⟨b,y⟩ := stitch a (indexed e)
  let P := fun i Z => ∃ v, Mark (run p (run b Z)) i v ∧
    Shows (Consumer.queries v) (run (indexed w) Z)
  have u : Test P := by
    apply Test.ex (F:=fun i v Z => Mark (run p (run b Z)) i v ∧
      Shows (Consumer.queries v) (run (indexed w) Z))
    exact ((test_comp p b (ident.left.pair ident.right)).congr fun _ _ => bit_one).both
      (test_dep (indexed w) (Consumer.queriesPC ident.right))
  obtain ⟨r,t⟩ := u
  refine ⟨r,fun B A X Y g f h j => ?_⟩
  rw [← t]
  unfold Output at h
  simp only [P,atTest,OpenAt,y _ _ _ g f,h,Consumer.queries_spec]

def CatForward (A : Real M) (n e : N M) (p r : Op M) :=
  ∀ T G X Y, Output (lo e) (join (bank A T n n) G) X →
    Output (hi e) (join (bank A T n n) G) Y → ∀ j,
    Hits r (graph (join (bank A T n n) G)) j ↔ OpenAt (atTest p A X) j Y

def MixForward (A : Real M) (n e : N M) (p r : Op M) :=
  ∀ T G R X Y, Output (lo (hi e)) (join (join (bank A T n n) G) R) X →
    Output (lo (hi (hi e))) (join (join (bank A T n n) G) R) Y → ∀ j,
    Hits r (graph (join (join (bank A T n n) G) R)) j ↔ OpenAt (atTest p A X) j Y

theorem cat_forward (A : Real M) (n e : N M) (p : Op M) : ∃ r, CatForward A n e p r := by
  obtain ⟨a,h⟩ := extract_base A n
  obtain ⟨d,g⟩ := drop_last a
  obtain ⟨r,t⟩ := forward_program p d (lo e) (hi e)
  exact ⟨r,fun T G X Y => t _ _ X Y ((g _ G).trans (h T))⟩

theorem mix_forward (A : Real M) (n e : N M) (p : Op M) : ∃ r, MixForward A n e p r := by
  obtain ⟨a,h⟩ := extract_base A n
  obtain ⟨d,g⟩ := drop_last a
  obtain ⟨b,v⟩ := drop_last d
  obtain ⟨r,t⟩ := forward_program p b (lo (hi e)) (lo (hi (hi e)))
  exact ⟨r,fun T G R X Y => t _ _ X Y ((v _ R).trans ((g _ G).trans (h T)))⟩

end CohenWords.Internal

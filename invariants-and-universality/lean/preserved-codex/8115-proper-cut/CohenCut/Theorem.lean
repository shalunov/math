import CohenCut.Fair
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly

theorem double_random (p : ArithmeticRandom y r) : MartinLof (jump (jump y)) r := by
  obtain ⟨F,_,h,d⟩ := internal_conull (jump (jump y))
  have a := (Letters.fixed (TLe.refl y)).jumped.jumped.random (Letters.input y)
  exact not_not.mp fun n => p y rfl F (a.neg.congr fun z _ => (h z).symm) d ((h r).mpr n)

theorem conull_iff (dc : DC M) (B G : Real M) :
    conull B G ↔ ∃ H : M.obj, FairNull M H ∧ ∀ r : Real M, ¬M.mem r.v H → recovers B G r := by
  constructor
  · rintro ⟨E,h,b⟩
    obtain ⟨H,w⟩ := set_of_arith (exceptional_arithmetic B G)
    refine ⟨H,fair_of_small w ⟨E,h,fun r d => ?_⟩,fun r v => ?_⟩
    · exact not_not.mp fun n => (exceptional_iff _ _ _).mp d (b r n)
    exact not_not.mp fun n => v ((w _).mpr ((exceptional_iff _ _ _).mpr n))
  rintro ⟨H,h,v⟩
  obtain ⟨E,s,t⟩ := small_of_fair dc (fun _ => Iff.rfl) h
  exact ⟨E,s,fun r d => v r (fun p => d (t r p))⟩

/-- Name independence of the arithmetic-random condition. -/
theorem arithmetic_random_names (u : degree x = degree y) (r : Real M) :
    ArithmeticRandom x r ↔ ArithmeticRandom y r :=
  ⟨fun h z d => h z (d.trans u.symm),fun h z d => h z (d.trans u)⟩

/-- A cut admits a single presentation working on all arithmetic-random
last tapes, before the competing decomposition is given. -/
theorem simultaneous {A y K : Real M} (a : KCut A y K) :
    ∃ B G, degree B = degree K ∧ degree (join B G) = degree y ∧
      OneGeneric B G ∧ conull B G ∧ ∀ r, ArithmeticRandom y r → recovers B G r := by
  obtain ⟨_,_,_,B,G,b,d,g,h⟩ := a
  exact ⟨B,G,b,d,g,h,fun _ z => ar_recovers h d (random_to_AR z)⟩

/-- Edition XV, Theorem 8.11.5. The arithmetic-random branch is stated
through native FairNull sets. The category and cone hypotheses are only
needed to supply many cuts, as established by many_cuts. -/
theorem theorem_8_11_5 (A y K : Real M) (a : KCut A y K)
    (x : Real M) (z : degree x = degree y ∨
      ∃ r, ArithmeticRandom y r ∧ degree x = degree (join y r))
    (V s : Real M) (p : degree x = degree (join V s)) (u : MartinLof (jump (jump V)) s) :
    degree (jump (jump (join V K))) = degree (join (jump (jump V)) K) ∧
    degree (join (jump (jump V)) K) = degree (join (jump (jump V)) y) ∧
    degree (join (jump (jump V)) y) = degree (jump (jump (join V y))) ∧
    (degree (join V y) = degree x →
      degree (join (jump (jump V)) K) = degree (jump (jump x)) ∧
      degree (join (jump (jump V)) K) = degree (join (jump (jump V)) s) ∧
      MartinLof (jump (jump V)) s) ∧
    (¬TLe y V → ¬TLe K (jump (jump V))) := by
  apply replacement a x _ V s p u
  rcases z with e|⟨r,h,e⟩
  · exact .inl e
  exact .inr ⟨r,random_to_AR h,e⟩

theorem same_tape {A y K : Real M} (a : KCut A y K) (V s : Real M)
    (p : degree y = degree (join V s)) (u : MartinLof (jump (jump V)) s) :
    degree (jump (jump y)) = degree (join (jump (jump V)) K) ∧
    degree (join (jump (jump V)) K) = degree (join (jump (jump V)) s) ∧
    TLe s (join (jump (jump V)) K) ∧ ¬TLe y K := by
  have g := (join_l V s).trans ((degree_eq _ _).mp p).2
  have h := (degree_eq _ _).mpr ⟨join_le g (TLe.refl y),join_r _ _⟩
  obtain ⟨q,e,_⟩ := (theorem_8_11_5 _ _ _ a y (.inl rfl) V s p u).2.2.2.1 h
  exact ⟨q.symm,e,(join_r _ _).trans ((degree_eq _ _).mp e).2,a.2.2.1⟩

end CohenCut

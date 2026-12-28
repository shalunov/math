import FragWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def Agrees (V : ZFCModel.{0}) (H : V.obj) (φ : Formula) (A : V.obj) :=
  ∀ s : Nat → V.obj, (∀ i, V.mem (s i) A) → (Sat V A s φ ↔ Sat V H s φ)

def Elementary (V : ZFCModel.{0}) (H : V.obj) (l : List Formula) (A : V.obj) :=
  ∀ φ ∈ l, Agrees V H φ A

theorem agrees (h : Universe V k χ H) (φ : Formula) : Enough V H (Agrees V H φ) := by
  induction φ with
  | eq i j | mem i j | bot => exact Enough.base fun _ _ _ _ => Iff.rfl
  | imp p q ih jh =>
    exact (ih.both jh).apply fun _ _ b s m =>
      imp_congr (b.1 s m) (b.2 s m)
  | all p ih =>
    apply (ih.both (counter h p)).apply
    intro A sub b s m
    have lift : ∀ x, V.mem x A → (Sat V A (push x s) p ↔ Sat V H (push x s) p) := by
      intro x u
      apply b.1
      rintro (_|i)
      · exact u
      exact m i
    exact ⟨fun a => b.2 s m fun x u => (lift x u).mp (a x u),
      fun a x u => (lift x u).mpr (a x (sub _ u))⟩

theorem elementary (h : Universe V k χ H) (l : List Formula) :
    Enough V H (Elementary V H l) := by
  induction l with
  | nil => exact Enough.base fun _ _ _ m => (List.not_mem_nil m).elim
  | cons p l ih =>
    apply ((agrees h p).both ih).apply
    intro A _ b φ m
    rcases List.mem_cons.mp m with rfl|a
    · exact b.1
    exact b.2 φ a

def Ext (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A → (∀ z, V.mem z A → (V.mem z x ↔ V.mem z y)) → x = y

theorem extensional (h : Universe V k χ H) : Enough V H (Ext V) := by
  apply (agrees h (.all (.imp (.mem 0 1) (.mem 0 2)))).apply
  intro A sub b
  have w : ∀ x y, V.mem x A → V.mem y A → (∀ z, V.mem z A → V.mem z x → V.mem z y) →
      ∀ z, V.mem z H → V.mem z x → V.mem z y := by
    intro x y a c m
    apply (b (push x (V.env y)) ?_).mp m
    rintro (_|i)
    · exact a
    exact c
  intro x y a c m
  apply V.laws.ext
  intro z
  exact ⟨fun u => w x y a c (fun i k => (m i k).mp) _ (h.transitive _ (sub _ a) _ u) u,
    fun u => w y x c a (fun i k => (m i k).mpr) _ (h.transitive _ (sub _ c) _ u) u⟩

end IU13B2.Dyadic.Fragment

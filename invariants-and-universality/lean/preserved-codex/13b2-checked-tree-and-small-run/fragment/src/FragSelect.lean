import FragConditions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

def Collects (V : ZFCModel.{0}) (H : V.obj) (P : V.obj → V.obj → Prop) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A → (∃ z, V.mem z H ∧ P (V.ordered x y) z) →
    ∃ z, V.mem z A ∧ P (V.ordered x y) z

theorem collect {P : V.obj → V.obj → Prop} (t : V.Product H H T) (r : V.Rel T H f P) :
    Enough V H (Collects V H P) := by
  obtain ⟨g,d⟩ := V.relate T H (push f (V.env H))
    (fun s => (∃ z, V.mem z (s 3) ∧ V.atPair (s 2) (s 0) z) → V.atPair (s 2) (s 0) (s 1))
    (by int16410)
  change V.Rel T H g (fun i z => (∃ u, V.mem u H ∧ V.atPair f i u) → V.atPair f i z) at d
  apply (pick t d ?_).apply
  · intro A sub w x y a b k
    obtain ⟨z,m,l⟩ := w x y a b
    obtain ⟨i,e,u⟩ := k
    have h := (t _).mpr ⟨_,_,sub _ a,sub _ b,rfl⟩
    exact ⟨_,m,(r.2 _ _ h (sub _ m)).mp (l ⟨_,e,(r.2 _ _ h e).mpr u⟩)⟩
  intro x y a _
  by_cases h : ∃ u, V.mem u H ∧ V.atPair f (V.ordered x y) u
  · obtain ⟨z,m,n⟩ := h
    exact ⟨_,m,fun _ => n⟩
  exact ⟨_,a,fun u => (h u).elim⟩

end IU13B2.Dyadic.Fragment

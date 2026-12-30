import B2IssuerWiden
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}



variable {C₁ C₂ : V.obj → (Nat → V.obj) → Prop}
variable {C₃ : V.obj → (Nat → V.obj) → V.obj → Prop}

/-- First-order tests over a transitive rank domain. Free variables
    are actual members of that domain. -/
def relativeTicket (V : ZFCModel.{0}) (p : V.obj → (Nat → V.obj) → Prop) :=
  ∃ f, ∀ U, V.isTrans U → ∀ s, (∀ n, V.mem (s n) U) →
    (sharpClassSat V.mem (fun x => V.mem x U) s f ↔ p U s)

theorem relativeTicket.bounded (f : SharpBoundedFormula)
    (p : ∀ U s, f.sat V s ↔ C₁ U s) : relativeTicket V C₁ := by
  exact ⟨f.compile,fun U t s h =>
    (f.absolute (fun z => V.mem z U) (fun _ _ a b => t _ a _ b) s h).trans (p U s)⟩

theorem relativeTicket.imp (p : relativeTicket V C₁) (q : relativeTicket V C₂) :
    relativeTicket V (fun u s => C₁ u s → C₂ u s) := by
  obtain ⟨a,x⟩ := p
  obtain ⟨b,y⟩ := q
  refine ⟨.imp a b,fun u t s m => ?_⟩
  rw [sharpClassSat,x _ t _ m,y _ t _ m]

theorem relativeTicket.neg (p : relativeTicket V C₁) :
    relativeTicket V (fun u s => ¬ C₁ u s) :=
  p.imp (relativeTicket.bounded .bot (fun _ _ => by rw [SharpBoundedFormula.sat]))

theorem relativeTicket.congr (p : relativeTicket V C₁)
    (e : ∀ u s, C₁ u s ↔ C₂ u s) : relativeTicket V C₂ := by
  obtain ⟨f,h⟩ := p
  exact ⟨f,fun u t s m => (h _ t _ m).trans (e u s)⟩

theorem relativeTicket.both (p : relativeTicket V C₁) (q : relativeTicket V C₂) :
    relativeTicket V (fun u s => C₁ u s ∧ C₂ u s) :=
  (p.imp q.neg).neg.congr (by intro u s; tauto)

theorem relativeTicket.either (p : relativeTicket V C₁) (q : relativeTicket V C₂) :
    relativeTicket V (fun u s => C₁ u s ∨ C₂ u s) :=
  (p.neg.imp q).congr (by intro u s; tauto)

theorem relativeTicket.iff (p : relativeTicket V C₁) (q : relativeTicket V C₂) :
    relativeTicket V (fun u s => C₁ u s ↔ C₂ u s) :=
  ((p.imp q).both (q.imp p)).congr (by intro u s; exact iff_iff_implies_and_implies.symm)

theorem relativeTicket.each
    (p : relativeTicket V (fun u s => C₃ u (fun i => s (i+1)) (s 0))) :
    relativeTicket V (fun u s => ∀ x, V.mem x u → C₃ u s x) := by
  obtain ⟨f,h⟩ := p
  refine ⟨.all f,fun u t s m => ?_⟩
  rw [sharpClassSat]
  refine forall_congr' fun x => imp_congr_right fun xu => ?_
  exact h u t (push x s) (by rintro (_|k); exact xu; exact m k)

theorem relativeTicket.some
    (p : relativeTicket V (fun u s => C₃ u (fun i => s (i+1)) (s 0))) :
    relativeTicket V (fun u s => ∃ x, V.mem x u ∧ C₃ u s x) := by
  have z := relativeTicket.each (C₃ := fun u s x => ¬ C₃ u s x) p.neg
  exact z.neg.congr (by intro u s; simp)


end IU13B2.Dyadic.InternalTree.Loom

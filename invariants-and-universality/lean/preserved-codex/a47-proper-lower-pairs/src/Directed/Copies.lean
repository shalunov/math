import Directed.Observation
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

variable {I : M.obj} {F : Obs M} {μ : Real M → Real M}

def StableLabel (J : Real M → M.obj) (X : Real M) :=
  AE (fun t => J (join X t) = J X)

def replica (I : M.obj) (R Z : Real M) (i k : N M) :=
  join (entry M I i) (perm R Z k)

/-- Countable simultaneous transfer of stability to the explicit masks.
Only the individual marginal laws are used. -/
theorem stable_copies (ad : AD M) (g : DegreeMap J)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i)) (R : Real M) :
    AE (fun Z => ∀ i, i < n → ∀ k,
      J (replica I R Z i k) = J (entry M I i) ∧
      Same (F (replica I R Z i k)) (F (entry M I i))) := by
  let L := fun i z =>
    i < n → J (join (entry M I i) z) = J (entry M I i) ∧
      Same (F (join (entry M I i) z)) (F (entry M I i))
  have l : ChoiceDef M L := by
    intro Γ A i x a b
    let t := entryD (V.const I) a
    exact (a.lt (Num.const n)).imp
      (((g.1.graph (t.join b)).eq (g.1.graph t)).and (q (t.join b) t))
  have w (i) : AE (L i) := by
    by_cases h : i < n
    · exact ((st i h).1.both (st i h).2).mono fun _ r _ => r
    exact certain fun _ e => (h e).elim
  have u := all_fair ad l w
  let H := fun (_ : N M) z => ∀ i, L i z
  have e : ChoiceDef M H := by
    intro Γ A i x _ b
    apply D.allN
    exact l (Num.norm (V.last A)) b.up
  exact (perm_fair (F:=H) ad R e (fun _ => u)).mono fun _ t i h k => t k i h

theorem enlarged_upper (v : inFiber J B (join P R) T X)
    (e : J (join X (perm R Z k)) = J X) :
    inFiber J B (join P R) (join T Z) (join X (perm R Z k)) := by
  obtain ⟨p,l,t⟩ := v
  obtain ⟨a,b⟩ := (degree_eq _ _).mp t
  let Y := join X (perm R Z k)
  have r : TLe R (join T Z) := (((join_r _ _).trans (join_r _ _)).trans a).trans (join_l _ _)
  have u : TLe (join X (join P R)) (join Y (join P R)) :=
    join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _)
  refine ⟨p.trans (join_l _ _),e.trans l,(degree_eq _ _).mpr ⟨?_,?_⟩⟩
  · have z := a.trans (join_l T Z)
    exact join_le (join_le ((join_l _ _).trans z) (perm_le r (join_r _ _) k))
      ((join_r _ _).trans z)
  refine join_le (b.trans u) ?_
  have m : TLe R (join Y (join P R)) := (join_r _ _).trans (join_r _ _)
  have n : TLe (perm R Z k) (join Y (join P R)) := (join_r _ _).trans (join_l _ _)
  have w := perm_le m n k
  rw [perm_cancel] at w
  exact w

def Copies (J : Real M → M.obj) (P B T R Z : Real M) (I : M.obj) (n : N M) :=
  (∀ i, i < n → ∀ k, inFiber J B (join P R) (join T Z) (replica I R Z i k)) ∧
  ∀ i, i < n → ∀ j, j < n → ∀ k l, k ≠ l →
    degree (replica I R Z i k) ≠ degree (replica I R Z j l)

/-- The lists at all internal k share a single tape Z. If two different
lists share a degree, that degree computes the entire omitted label. -/
theorem distinct_copies (h : High J P C) (v : TLe C B)
    (q : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (u : ∀ i, i < n → ∀ k, J (replica I R Z i k) = J (entry M I i)) :
    Copies J P B T R Z I n := by
  have z (i) (w : i < n) (k) :
      inFiber J B (join P R) (join T Z) (replica I R Z i k) :=
    enlarged_upper (q i w) (u i w k)
  refine ⟨z,?_⟩
  intro i a j _ k l e t
  have r := (degree_eq _ _).mp t
  exact h.omits (v.trans (z i a k).1) (z i a k).2.1
    (pair_recovers e (join_r _ _) ((join_r _ _).trans r.2)).1
end Directed

import Directed.Compact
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

/-- An equal number of disjoint binary cells strictly inside each
mixed-radix interval. The bound is only on the integer remainder. -/
structure Packing (g : Arithmetic M) (L : Real M → Fn M) (n k : N M) where
  depth : N M
  width : N M
  gap : N M
  fit : plus (times width (count (Word g n))) gap = pow depth
  small : stretch gap k ≤ pow depth
  atCell : Fn M
  internal : Inside atCell
  level : ∀ i w, i < width → Word g n w → Level depth (atCell (cp i w))
  disjoint : ∀ i w j v, i < width → Word g n w → j < width → Word g n v →
    atCell (cp i w) = atCell (cp j v) → cp i w = cp j v
  hit : ∀ i w X, i < width → Word g n w → atCell (cp i w) = Cyl X depth →
    IU823FO.tab n (L X) = w

namespace Packing
variable (s : Packing g L n k) {E : N M → Prop}

def fills (E : N M → Prop) (X : Real M) :=
  ∃ i w, i < s.width ∧ Word g n w ∧ E w ∧ s.atCell (cp i w) = Cyl X s.depth

theorem fillsD (d : LocalPred M E) : Region M (s.fills E) := by
  intro Γ A X x
  apply D.exN
  apply D.exN
  let i := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact (i.lt (Num.const _)).and ((wordD _ _ w).and ((d w).and
    (((FnV.fixed s.internal).call (i.cp w)).eq (cylD x.up.up (Num.const _)))))

theorem fillsL (E : N M → Prop) : Local s.depth (s.fills E) := by
  intro X Y t p
  unfold fills at *
  rwa [←cyl_eq t]

theorem fills_size (d : LocalPred M E) :
    size (s.fills E) s.depth = times s.width (tally g n E) := by
  have h := copies_card (Z:=fun w => Word g n w ∧ E w)
    (fun i => (wordD g n i).and (d i)) (tally_card g n d) s.width
  apply Card.value (h.map s.internal _ _)
  · rintro _ _ ⟨i,w,l,⟨p,_⟩,rfl⟩ ⟨j,v,m,⟨q,_⟩,rfl⟩
    exact s.disjoint i w j v l p m q
  intro z
  constructor
  · rintro ⟨X,rfl,i,w,l,p,a,t⟩
    exact ⟨_,⟨i,w,l,⟨p,a⟩,rfl⟩,t⟩
  rintro ⟨_,⟨i,w,l,⟨p,a⟩,rfl⟩,rfl⟩
  obtain ⟨X,t⟩ := s.level i w l p
  exact ⟨X,t,i,w,l,p,a,t⟩

theorem reads {X : Real M} (h : s.fills E X) : E (IU823FO.tab n (L X)) := by
  obtain ⟨i,w,l,p,t,e⟩ := h
  rw [s.hit _ _ _ l p e]
  exact t

def core (X : Real M) := s.fills (Word g n) X

theorem coreD : Region M s.core := s.fillsD (wordD _ _)

theorem core_size : size s.core s.depth = times s.width (count (Word g n)) := by
  have h : tally g n (Word g n) = count (Word g n) := by simp [tally]
  exact (s.fills_size (wordD g n)).trans (congrArg (times s.width) h)

theorem skips : Thin (fun X => ¬s.core X) k := by
  apply Reading.clopen_thin (fun x => (s.coreD x).neg) (s.fillsL _).neg
  have h := size_add (T:=fun _ => True) s.coreD (fun x => (s.coreD x).neg)
    (s.fillsL _) (fun _ a b => b a) (fun _ => iff_of_true trivial (Classical.em _))
  have u : size (M:=M) (fun _ => True) s.depth = pow s.depth := by
    have e : slice (M:=M) (fun _ => True) s.depth = Level s.depth := by
      funext w
      exact propext ⟨fun ⟨x,t,_⟩ => ⟨x,t⟩,fun ⟨x,t⟩ => ⟨x,t,trivial⟩⟩
    rw [size,e,(level_count _).value]
  rw [u,s.core_size,←s.fit] at h
  change stretch (size (fun x => ¬s.core x) s.depth) k ≤ pow s.depth
  rw [←cancel h]
  exact s.small

theorem paid {F : N M → Prop} (d : LocalPred M E) (e : LocalPred M F)
    (a : tally g n E = tally g n F) (y : Thin (fun X => E (IU823FO.tab n (L X))) k) :
    Thin (s.fills F) k := by
  have h := clopen_price (s.fillsD d) (s.fillsL E) (y.sub (fun _ p => s.reads p))
  rw [s.fills_size d,a,←s.fills_size e] at h
  exact Reading.clopen_thin (s.fillsD e) (s.fillsL F) h

end Packing

end Product

end Directed

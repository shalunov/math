import FirstJump.Internal.Estimates.Lower
import FirstJump.Coding.Internal

/-! Lower bound at the true coded vertex. Lane 0 supplies r, lane 1 supplies
the independent u, lane 2 supplies t. Keep the outer cylinder and selector
on the event side and undo their normalization on the price side. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
variable {T : Real M → Real M} {B W : Real M → Real M → Real M → Prop}
    {P : Real M → Prop} {x : Real M} {q : Selector M} {a b : Dyad M}

def TriRegion (M : Model.{u}) (B : Real M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {X Y Z}, RV A X → RV A Y → RV A Z →
    D A (fun z => B (X z) (Y z) (Z z))

def seed (y : Real M) := join (lane 0 y) (lane (S 1) y)
theorem seedD {Y : Γ → Real M} (y : RV A Y) : RV A (fun z => seed (Y z)) :=
  (laneD (Num.const _) y).join (laneD (Num.const _) y)

def event (T : Real M → Real M) (P : Real M → Prop) (q : Selector M)
    (B : Real M → Real M → Real M → Prop) (z : Real M → Real M) (y : Real M) :=
  P y ∧ q.Hit (lane 0 y) (lane 1 y) ∧ B (z y) (T (lane 0 y)) (lane 1 y)

def prefixVertex (s : Fn M) (x : Real M) (i : N M) (y : Real M) := vd s i x (seed y)
def vertex (s : Fn M) (x : Real M) (y : Real M) := v s x (seed y)

theorem eventD {Y Z : Γ → Real M} (t : InModel T) (p : Region M P)
    (q : Selector M) (e : TriRegion M B) (y : RV A Y) (z : RV A Z) :
    D A (fun i => P (Y i) ∧ q.Hit (lane 0 (Y i)) (lane 1 (Y i)) ∧
      B (Z i) (T (lane 0 (Y i))) (lane 1 (Y i))) :=
  (p y).and ((q.hitD (laneD (Num.const _) y) (laneD (Num.const _) y)).and
    (e z (t (laneD (Num.const _) y)) (laneD (Num.const _) y)))

theorem ae_vertex {s : Fn M} (ad : AD M) (c : Regular T)
    (law : Marginal T a) (h : Clock s)
    (j : TriRegion M B) (w : TriRegion M W)
    (e : ∀ z, PairNull (fun m u => B z m u ∧ ¬W z m u))
    (x : Real M) (P : Real M → Prop) (q : Selector M) (i : N M) :
    NullSet (fun y => event T P q B (prefixVertex s x i) y ∧
      ¬ event T P q W (prefixVertex s x i) y) := by
  obtain ⟨_,f,d,g⟩ := finite_range h i
  intro k
  apply (ae_selected (Z:=fun z m u => B z m u ∧ ¬W z m u)
    (v:=prefixVertex s x i) ad c law (fun z m u => (j z m u).and (w z m u).neg)
    e d (fun y => let ⟨l,_,r⟩ := g x (seed y); ⟨l,r⟩) P q k).sub
  exact fun _ t => ⟨t.1.1,t.1.2.1,t.1.2.2,fun b => t.2 ⟨t.1.1,t.1.2.1,b⟩⟩

def deflate (b : Dyad M) (L : N M) : Dyad M := ⟨b.num,plus b.exp L⟩

theorem deflate_mono (h : a ≤ b) (L : N M) : deflate a L ≤ deflate b L := by
  change stretch a.num (plus b.exp L) ≤ stretch b.num (plus a.exp L)
  rw [stretch_assoc,stretch_assoc]
  exact stretch_mono _ h

theorem selected_lower {F : N M → Dyad M} {r C : N M} (L : N M)
    (ad : AD M) (c : Regular T) (law : Marginal T a) (h : Majorant H)
    (p : Region M P) (j : TriRegion M B) (w : TriRegion M W)
    (o : ∀ m u, Overt (fun z => B z m u))
    (e : ∀ z, PairNull (fun m u => B z m u ∧ ¬W z m u))
    (price : ∀ i, Ceiling (event T P q W (prefixVertex (Coding.Internal.plan H) x i))
      (deflate (F i) (plus L q.k)))
    (f : InternalSeq F) (steps : Steps r C F) (cut : Under r C F b) :
    Ceiling (event T P q B (vertex (Coding.Internal.plan H) x)) (deflate b (plus L q.k)) := by
  have k := (coding h).1
  have t : Region M (event T P q B (vertex (Coding.Internal.plan H) x)) :=
    fun y => eventD c.1 p q j y (vD (FnV.fixed k.inside) (RV.const x) (seedD y))
  have v : ChoiceDef M (fun i => event T P q B (prefixVertex (Coding.Internal.plan H) x i)) :=
    fun i y => eventD c.1 p q j y (vdD (FnV.fixed k.inside) i (RV.const x) (seedD y))
  obtain ⟨d,g⟩ := cut.later f steps
  refine eventual_price ad t v ?_ (ae_vertex ad c law k j w e x P q)
    ⟨d,fun i l => (price i).mono (deflate_mono (Dyad.le_of (g i l)) _)⟩
  rintro y ⟨u,r,z⟩
  obtain ⟨m,l⟩ := o _ _ _ z
  exact ⟨m,fun i a => ⟨u,r,l _ (fun j t => (agree_limit _ _ _ a j t).symm)⟩⟩

end FirstJump.Internal.Estimates

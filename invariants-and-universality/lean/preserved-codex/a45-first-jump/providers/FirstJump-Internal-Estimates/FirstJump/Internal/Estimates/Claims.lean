import FirstJump.Internal.Estimates.WordGrid
import FirstJump.Internal.Estimates.Formulas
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
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {C : Real M → Real M} {s : Fn M}
  {Q : Γ → Selector M} {R U Y₁ Y₂ : Γ → Real M}
  {I J : Γ → N M}

def die (y : Real M) := lane (S (S 1)) y
def input (X y : Real M) := join (action X (lane 0 y)) (lane 1 y)

def claim (E : Real M) (β C : Real M → Real M) (s row : Fn M)
    (n : N M) (q : Selector M) (x X y : Real M) :=
  q.Hit (lane 0 y) (lane 1 y) ∧
    Majorants.Internal.Event E (β (vertex s x y)) (C (vertex s x y)) (row n)
      (input X y) (die y)

def finiteClaim (E : Real M) (β C : Real M → Real M) (s row : Fn M)
    (n : N M) (q : Selector M) (x X : Real M) (j : N M) (y : Real M) :=
  q.Hit (lane 0 y) (lane 1 y) ∧
    Fiber E (β (prefixVertex s x j y)) (C (prefixVertex s x j y)) (row n)
      j (input X y) (die y)

theorem selectorD (q : Selector M) : SelectorV A (fun _ => q) :=
  ⟨Num.const _,Num.const _,Num.const _⟩
theorem SelectorV.hit (q : SelectorV A Q) (y : RV A R) (u : RV A U) :
    D A (fun z => (Q z).Hit (R z) (U z)) :=
  (q.read y).eq (cylD u q.k)

theorem event_formula (E : Real M) (b : RV A R) (c : RV A U) (n : Num A I)
    (r : RV A Y₁) (y : RV A Y₂) :
    D A (fun z => Majorants.Internal.Event E (R z) (U z) (I z) (Y₁ z) (Y₂ z)) :=
  let w := Num.norm (V.last A)
  D.exN ((liveD E b.up c.up n.up w).and
    ((inCylD r.up w.hi.hi.lo).and (inCylD y.up w.hi.hi.hi)))

theorem inputD (x : RV A Y₁) (y : RV A Y₂) :
    RV A (fun z => input (Y₁ z) (Y₂ z)) :=
  (transformD M (laneD (Num.const 0) y) x).join (laneD (Num.const 1) y)

theorem claimD (E : Real M) (b : InModel β) (c : InModel C)
    (h : Inside s) (r : Inside row) (n : Num A I) (q : SelectorV A Q)
    (u : RV A U) (x : RV A Y₁) (y : RV A Y₂) :
    D A (fun z => claim E β C s row (I z) (Q z) (U z) (Y₁ z) (Y₂ z)) :=
  let a := vD (FnV.fixed h) u (Estimates.seedD y)
  (q.hit (laneD (Num.const 0) y) (laneD (Num.const 1) y)).and
    (event_formula E (b a) (c a) ((FnV.fixed r).call n) (inputD x y)
      (laneD (Num.const _) y))

theorem finite_formula (E : Real M) (b : InModel β) (c : InModel C)
    (h : Inside s) (row : Fn M) (n : N M) (q : Selector M) (x X : Real M) :
    ChoiceDef M (finiteClaim E β C s row n q x X) := by
  intro Γ A I Y j y
  let a := vdD (FnV.fixed h) j (RV.const x) (Estimates.seedD y)
  exact (q.hitD (laneD (Num.const _) y) (laneD (Num.const _) y)).and
    (Majorants.Internal.trialD E (b a) (c a) (Num.const _) j
      ((inputD (RV.const X) y).join (laneD (Num.const _) y)))

theorem reaches (b : PrefixContinuous β)
    (c : ∀ z i, ∃ m, ∀ y, Agree z y m → Majorants.Internal.Reads (C z) (C y) i)
    {y : Real M} (p : claim E β C s row n q x X y) :
    ∃ i, ∀ j, i ≤ j → finiteClaim E β C s row n q x X j y := by
  let z := vertex s x y
  obtain ⟨l,w,a,u,t⟩ := (event_iff _ _ _ _ _ _).mp p.2
  obtain ⟨m,e⟩ := persistent (E:=E) (h:=row n) (b:=β z) l
  obtain ⟨i,r⟩ := b z m
  obtain ⟨k,f⟩ := c z m
  refine ⟨plus l (plus i k),fun j v => ?_⟩
  have g : Agree z (prefixVertex s x j y) (plus i k) :=
    fun _ o => (agree_limit s x (seed y) (ll (leQ _ _) v) _ o).symm
  have d := ll (leP _ _) v
  exact ⟨p.1,w,⟨tll a.1 d,ll a.2.1 d,ll a.2.2 d⟩,
    e (r _ (g.mono (leP _ _))) (f _ (g.mono (leQ _ _))) w a.1 u,t⟩

end FirstJump.Internal.Estimates

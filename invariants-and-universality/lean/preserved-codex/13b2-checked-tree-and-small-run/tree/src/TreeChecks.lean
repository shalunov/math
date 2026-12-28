import TreeLocality
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

theorem active_eq (h : Stem V V.omega (C V) s) (hi : V.mem i V.omega) :
    Active V V.omega (C V) s i x ↔ Active V V.omega (C V) s i y := by
  obtain ⟨l,_,e⟩ := h
  exact (Fragment.active_span e hi).trans (Fragment.active_span e hi).symm

theorem carry (h : Short V t n) (a : MatchesWord V x u n)
    (p : Out V V.omega (C V) t i x z) :
    V.sub i n ∧ Out V V.omega (C V) t i u z := by
  obtain ⟨o,k,hk,r,b,j,d⟩ := p
  have g := h i k r z j
  exact ⟨g.1,o,k,hk,r,b,j,chain (turn (shrink a g.2)) d⟩

theorem stable (p : Stem V V.omega (C V) s) (h : Short V t n)
    (a : MatchesWord V x u n) (b : MatchesWord V y v n)
    (c : Tests V V.omega (C V) t s x y) : Tests V V.omega (C V) t s u v := by
  intro i m d z w k
  obtain ⟨l,r⟩ := carry h (turn a) k
  exact chain (turn (shrink b l)) (c _ m (mt (active_eq p m).mp d) _ w r)

def Refused (V : ZFCModel.{0}) (o c a D s m u v : V.obj) :=
  ∀ t K p, V.mem p D → p = V.ordered t K →
    ¬ Compare V o c a s K t K ∧
    (V.sub s t → ∃ j x y, V.mem j m ∧ V.atPair u j x ∧ V.atPair v j y ∧
      ¬ Tests V o c t s x y)

def CollisionFree (V : ZFCModel.{0}) (a m u v : V.obj) :=
  ∀ j x y, V.mem j m → V.atPair u j x → V.atPair a x y → V.atPair v j y

def Distinct (V : ZFCModel.{0}) (m u : V.obj) :=
  ∀ i j x, V.mem i m → V.mem j m → V.atPair u i x → V.atPair u j x → i = j

theorem distinct_map (h : V.Map u m Y) : Distinct V m u ↔ V.InjOn u m := by
  constructor
  · intro p i j a b e
    have w := (h.2 i a).2
    rw [e] at w
    exact p _ _ _ a b w (h.2 _ b).2
  exact fun p _ _ _ a b e f => p _ _ a b ((map_at h e).trans (map_at h f).symm)

def Panel (V : ZFCModel.{0}) (a D s m u v : V.obj) :=
  V.mem m V.omega ∧ V.Map u m (C V) ∧ V.Map v m (C V) ∧ Distinct V m u ∧
    CollisionFree V a m u v ∧ Refused V V.omega (C V) a D s m u v

end IU13B2.Dyadic.InternalTree

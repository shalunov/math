import Directed.MajorityWord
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

theorem proposal_unique (h : Inside f)
    (a : proposal f d i Y w s) (c : proposal f d i Y w t) : s = t := by
  obtain ⟨X,p,rfl,n,r⟩ := a
  obtain ⟨Z,q,rfl,m,z⟩ := c
  have u := own Z (lo w)
  rw [q,←p] at u
  let j := plus (plus n m) (plus (lo w) d)
  exact wins_unique (j:=j) h (agreeCyl u) (leQ _ _)
    (r _ (ll (leP _ _) (leP _ _))) (z _ (ll (leQ _ _) (leP _ _)))

def Strong (f : Fn M) (i : N M) (X : Real M) (m d : N M) :=
  ∃ n, ∀ j, n ≤ j → wins f i j (viewAt f j i X) X m d

theorem strongD (h : Inside f) (i : N M) (X : Real M) (d : N M) :
    LocalPred M (fun m => Strong f i X m d) := by
  intro Γ A _ v
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (n.le j).imp (winsD h (Num.const i) j
    (viewD h j (Num.const i) (RV.const X)) (RV.const X) v.up.up (Num.const d))

theorem strong_prediction (h : Inside f)
    (a : ∀ j, b₀ ≤ j → viewAt f j i X = Cyl (signal F τ i X) j)
    (u : Strong f i X (times n d) d) :
    Right F τ (predict f d) d i n X := by
  let Y := signal F τ i X
  let w := Cyl X (times n d)
  have p : proposal f d i Y w (Cyl X (times (S n) d)) := by
    obtain ⟨m,l⟩ := u
    refine ⟨X,?_,?_,plus m b₀,fun j r => ?_⟩
    · rw [show lo w = times n d from lo_tab _ _]
    · rw [show lo w = times n d from lo_tab _ _,timesS]
    rw [show lo w = times n d from lo_tab _ _]
    have e := l j (ll (leP _ _) r)
    rwa [a j (ll (leQ _ _) r)] at e
  have q : LocalPred M (proposal f d i Y w) :=
    fun z => proposalD h d (Num.const i) (RV.const Y) (Num.const w) z
  exact proposal_unique h (min_spec q ⟨_,p⟩).1 p

theorem strong_tail (h : Inside f)
    (a : ∀ j, b₀ ≤ j → viewAt f j i X = Cyl (signal F τ i X) j)
    (v : ∃ s, ∀ n, s ≤ n → Strong f i X (times n d) d) :
    Revealed F τ (predict f d) d i X := by
  obtain ⟨s,r⟩ := v
  exact ⟨s,fun n e => strong_prediction h a (r n e)⟩

end Predictor

end Directed

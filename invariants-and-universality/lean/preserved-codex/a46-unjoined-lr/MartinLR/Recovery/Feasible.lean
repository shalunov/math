import MartinLR.Recovery.Adherent
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed
open FirstJump.Coding.Internal (Clock vd Later)
variable {Φ : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

open Triangle RR.Internal.Cubical
variable {D f h B : Real M} {e l p : N M}

def Candidates (E : Real M) (β C : Real M → Real M) (i : N M) (U : Real M)
    (r s : N M) (x y : Real M) :=
  Strip (lo r) (evenPart y) ∧ Kept U (lo (hi r)) (oddPart y) ∧
    TruePrice E β C (strong (data C i)) x (evenPart y) (oddPart y) i
      (lo s) (hi (hi r)) (lo (hi s)) (lo (hi (hi s))) (hi (hi (hi s)))

theorem candidates_def (d : ProjectionData Φ o H E i g β C τ μ) (U : Real M) :
    InternalFamily M (Candidates E β C i U) := by
  intro Γ A I J X Y r s x y
  let t := rankD (evenD y) r.lo
  exact (((Num.const 0).lt t).and (t.s.lt (stretchD (Num.const 1) r.lo))).and
    ((openD (RV.const U) r.hi.lo (oddD y)).neg.and
      (truePriceD d (strong_clock d.grid.internal) x (evenD y) (oddD y)
        s.lo r.hi.hi s.hi.lo s.hi.hi.lo s.hi.hi.hi))

def Domain (U : Real M) (l j : N M) (y : Real M) :=
  Strip l (evenPart y) ∧ Kept U j (oddPart y)

def Feasible (E : Real M) (β C : Real M → Real M) (i : N M) (U : Real M)
    (l j w : N M) (D x f y : Real M) :=
  Domain U l j y ∧ ∀ a, OpenAt D a (join x f) →
    Adherent (Candidates E β C i U) (cp l (cp j w)) a x y

theorem feasible_closed (c : Check (bit x) (Avoids (Candidates E β C i U)))
    (u : UniformOpen (join x f) D) (p : EffectivelyClosed x (Domain U l j)) (w : N M) :
    EffectivelyClosed (join x f) (Feasible E β C i U l j w D x f) := by
  obtain ⟨W,q,v⟩ := cut_code c (cp l (cp j w))
  obtain ⟨a,b,t⟩ := q
  have m : UniformOpen (join x f) W := ⟨a,Computes.trans (join_l x f) b,t⟩
  have g : Feasible E β C i U l j w D x f =
      fun y => Domain U l j y ∧ FitsScores D W (join x f) y := by
    funext y
    apply propext
    apply and_congr Iff.rfl
    exact ⟨fun l i t u => (v i y).mp u (l i t),
      fun l i t => not_not.mp (fun q => l i t ((v i y).mpr q))⟩
  rw [g]
  exact ec_inter (ec_mono p (join_l x f)) (closed_scores u m)

theorem feasible_true (a : Evidence E β C τ μ i x z h f e w D)
    (p : Strip l z) (t : Kept U j h) :
    Feasible E β C i U l j w D x f (join z h) := by
  obtain ⟨_,_,_,code,_,u⟩ := a
  refine ⟨by simpa only [Domain,even_join,odd_join] using And.intro p t,fun n v => ?_⟩
  apply adherent_self
  simp only [Candidates,lo_cp,hi_cp,even_join,odd_join]
  refine ⟨p,t,?_⟩
  apply u
  apply (code _ _).mpr
  simpa only [HighCut,lo_cp,hi_cp] using (code _ _).mp v

end MartinLR.Recovery.Hidden

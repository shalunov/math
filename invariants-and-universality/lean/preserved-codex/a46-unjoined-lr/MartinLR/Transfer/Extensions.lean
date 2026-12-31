import MartinLR.Transfer.LateGood
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

def Accept (i n w : N M) (T : Real M) :=
  ∃ j, O.clopen.hit i j T ∧ n≤O.n i ∧ Cyl (sample j) n=w

theorem acceptD (i : Num A I) (n : Num A L') (w : Num A U') (r : RV A R') :
    IU823FO.D A (fun z => Accept O (I z) (L' z) (U' z) (R' z)) := by
  let j := Num.norm (V.last A)
  apply IU823FO.D.exN
  exact (dynamicHit O i.up j r.up).and
    ((n.up.le ((FnV.fixed O.nPC.1).call i.up)).and ((cylD (sampleD j) n.up).eq w.up))

theorem accepts (p : O.clopen.hit i (Cyl D (O.n i)) T) (l : n≤O.n i) :
    Accept O i n (Cyl D n) T :=
  ⟨_,p,l,(cyl_eq ((agreeCyl (sample_mem _)).mono l)).symm⟩

theorem simultaneous (i n m : N M) (T : Real M) :
    sigma m (fun w => Grid.bit (Accept O i n w T)) ≤ pow (O.clopen.h i) := by
  let P := fun w j => O.clopen.hit i j T ∧ n≤O.n i ∧ Cyl (sample j) n=w
  have g : SeqDef M P := fun w j =>
    (O.clopen.hitD i j (RV.const _)).and
      (((Num.const _).le (Num.const _)).and ((cylD (sampleD j) (Num.const _)).eq w))
  let f := fun w => minim (P w)
  have u : Inside f := graph_exists (minD (P:=fun z => P (asN M z))
    (g (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have p : LocalPred M (fun w => Accept O i n w T) :=
    fun w => acceptD O (Num.const _) (Num.const _) w (RV.const _)
  have r (w) (h : Accept O i n w T) : P w (f w) :=
    (min_spec (P:=P w) (fun j => g (Num.const _) j) h).1
  obtain ⟨B,a,l⟩ := O.clopen.valid i _ ⟨T,rfl⟩
  have d : LocalPred M (fun w => O.clopen.hit i w T) :=
    fun w => O.clopen.hitD i w (RV.const _)
  have y := finite_level (n:=O.n i) d (fun _ ⟨i,h,_,e⟩ => l _ ((a.2 _).mpr ⟨i,h,e⟩))
  unfold Grid.bit
  rw [tally_eq]
  apply ll _ (clipped_bound (Lottery.look_in _) a l _)
  apply (tally_card p _).le y u (fun w b => (r w b.1).1)
  intro j k a b h
  rw [←(r j a.1).2.2,h,(r k b.1).2.2]

def prefixMass (k c n j w : N M) (T : Real M) :=
  Schedule.score (coins J O k) (Cut.mask C.K (cutOf c))
    (fun X => Grid.bit (Accept O ((J.board k).idAt j) n w X)) T

theorem prefixD (k c : N M) (j : Num A I) (n : Num A L') (w : Num A U') (r : RV A R') :
    Num A (fun z => prefixMass J O k c (L' z) (I z) (U' z) (R' z)) := by
  let d := (FnV.fixed (J.board k).idPC.1).call j
  let p := Cut.mask C.K (cutOf c)
  let a := coins J O k
  exact massD a (f:=fun z y => Grid.bit (Accept O ((J.board k).idAt (I z)) (L' z)
    (U' z) (fill p (R' z) y))) (Grid.bitD (acceptD O d.up n.up w.up
      (fillD (Cut.maskD _ _) r.up (Energy.pointD _ (Num.norm (V.last A))))))

theorem prefix_cap (k c n j m : N M) (T : Real M) :
    sigma m (fun w => prefixMass J O k c n j w T) ≤
      pow (O.clopen.h ((J.board k).idAt j))*Q J O k := by
  let i := (J.board k).idAt j
  let V := fun w x => Grid.bit (M:=M) (Accept O i n w x)
  have d : Scalar V := fun w x => Grid.bitD (acceptD O (Num.const _) (Num.const _) w x)
  have b := total_bound (coins J O k) (Cut.maskD C.K (cutOf c)) d (n:=m)
    (q:=pow (O.clopen.h i)) (fun x => simultaneous O i n m x) T
  exact ll b (.inl (times_comm _ _))

end Chunks
end Visits
end MartinLR.Transfer

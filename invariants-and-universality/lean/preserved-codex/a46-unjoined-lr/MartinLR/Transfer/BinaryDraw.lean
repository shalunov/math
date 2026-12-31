import MartinLR.Transfer.Concrete
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

namespace Binary
variable {h d p r' : N M} {P : N M → Prop}

def tail (T : Real M) (n : N M) := tape (fun j => IU823FO.bit T (n+j))
def row (p d : N M) (T : Real M) (i : N M) :=
  Cubical.rank (tail T (p+i*d)) d
def draw (p d h : N M) (T : Real M) := tab h (row p d T)

theorem tailD {I : Γ → N M} {X : Γ → Real M} (t : RV A X) (i : Num A I) :
    RV A (fun z => tail (X z) (I z)) :=
  FnV.tape (IU821FO.bitD t.up (i.up.add (Num.norm (V.last _))))

theorem tail_bit (T : Real M) (n j : N M) :
    IU823FO.bit (tail T n) j=IU823FO.bit T (n+j) := by
  have h : Inside (fun i => IU823FO.bit T (n+i)) :=
    graph_exists (IU821FO.bitD (RV.const _) ((Num.const _).add (Num.norm (V.root M))))
  exact (h.bit_tape j).trans (bit_bool _ _)

theorem rowD {I : Γ → N M} {X : Γ → Real M} (p d : N M) (t : RV A X) (i : Num A I) :
    Num A (fun z => row p d (X z) (I z)) :=
  rankD (tailD t ((Num.const p).add (timesD i (Num.const d)))) (Num.const d)

theorem rowIn (p d : N M) (T : Real M) : Inside (row p d T) :=
  graph_exists (rowD _ _ (RV.const _) (Num.norm (V.root M)))

theorem drawD {X : Γ → Real M} (p d h : N M) (t : RV A X) :
    Num A (fun z => draw p d h (X z)) :=
  Num.tab (r:=fun z => row p d (X z)) (Num.const h) (rowD p d t.up (Num.norm (V.last A)))

theorem valid (p d h : N M) (T : Real M) : Lottery.Box h (pow d) (draw p d h T) :=
  box_tab (rowIn _ _ _) (fun _ _ => rank_bound _ _)

theorem agree_rank (h : Cubical.rank T n = Cubical.rank T' n) : Agree T T' n :=
  agreeCyl (by rw [rank_inj h];exact IU821FO.own _ _)

theorem local_draw (a : Agree T T' (p+h*d)) : draw p d h T=draw p d h T' := by
  apply Cubical.tab_eq (rowIn _ _ _) (rowIn _ _ _)
  intro i hi
  apply rank_agree
  intro j hj
  rw [tail_bit,tail_bit,show p+i*d+j=p+(i*d+j) by grind]
  exact a _ (strictR _ (index_lt hi hj))

theorem recover_draw (b : Cubical.rank T p=Cubical.rank T' p)
    (g : draw p d h T=draw p d h T') : Agree T T' (p+h*d) := by
  intro n a
  rcases total p n with l|l
  · obtain ⟨u,e⟩ := apart l
    rw [e] at a ⊢
    have v : u<h*d := (total _ _).resolve_left (fun q => nlt (monoR _ q) a)
    obtain ⟨i,s,j,t,rfl⟩ := decompose v
    have m := congrArg (fun v => look v i) g
    dsimp only [draw] at m
    rw [look_tab (rowIn _ _ _) s,look_tab (rowIn _ _ _) s] at m
    have w := agree_rank m j t
    rwa [tail_bit,tail_bit,show p+i*d+j=plus p (i*d+j) by rw [plus_eq];grind] at w
  exact agree_rank b n l

theorem read_row (J : Journal C (join w X) e) (O : Observations Y) (i : N M) (T : Real M) :
    roll J O T i=draw (beginAt J O i) (width J i) (blocks J i) (lane 0 T) := by
  apply congrArg (IU823FO.tab _)
  funext j
  unfold atom row
  apply congrArg (fun x => Cubical.rank x _)
  unfold source tail offset
  apply congrArg tape
  funext n
  rw [lane_bit]

end Binary
end Visits
end MartinLR.Transfer

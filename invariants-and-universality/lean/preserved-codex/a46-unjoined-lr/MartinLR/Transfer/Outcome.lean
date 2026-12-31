import MartinLR.Transfer.KnownTicket
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}

def outcome (K : Real M) (z : N M) (Y : Real M) :=
  rule z (Mesh.pack (width z) (projection K z Y) (dimension z))

def priorWord (z : N M) (D : Real M) := S (Cyl D (prevLen (info z)))
def targetWord (z : N M) (D : Real M) := S (Cyl D (nextLen (info z)))

def tagOf (z : N M) :=
  let w := info z
  cp (lo w) (cp (lo (hi w)) (cp (lo (hi (hi w))) (lo (hi (hi (hi w))))))

def entry (K : Real M) (z : N M) (D T U : Real M) :=
  Signs.record (sampled (info z)) (priorWord z D) (targetWord z D) (threshold z)
    (outcome K z T) (outcome K z U)

def Possible (K : Real M) (R D : Real M) (z w : N M) :=
  ∃ T U, maps K z 1 R T ∧ maps K z 0 R U ∧ w=entry K z D T U

theorem ruleIn (z : N M) : Inside (rule z) :=
  let i := Num.norm (IU823FO.V.root M)
  graph_exists ((Num.const _).look (Num.cond (i.lt (Num.const _)) i (Num.const _)))

theorem available (v : Full K) (l : 2≤factor z) (R : Real M) (u : N M) :
    ∃ T, maps K z u R T := by
  obtain ⟨T,w⟩ := Mesh.Trial.total (ruleIn z) l (projection K z R) (u=1)
    (dimension z) (width z) (threshold z)
  refine ⟨Register.replace K (region z) (width z) T R,?_⟩
  exact on_rows (ruleIn z) l (fun _ _ => rfl) (fun i h =>
    (Register.assigned v (regionD z) (width z) T R i h).symm) w

theorem possible (v : Full K) (l : 2≤factor z) (R D : Real M) :
    ∃ w, Possible K R D z w :=
  let ⟨T,h⟩ := available v l R 1
  let ⟨U,r⟩ := available v l R 0
  ⟨_,T,U,h,r,rfl⟩

theorem random_projection (r : MartinLof Z R) (K : Real M) (z : N M) :
    Mesh.RandomRows (dimension z) Z (projection K z R) := by
  intro i _
  rw [projection,extract_lane _ (regionD _)]
  exact BitOrder.random_lane r _

theorem results (l : 2≤factor z) (r : MartinLof Z R) (p : Possible K R D z d)
    (b : maps K z u R T) :
    Signs.sampled d=sampled (info z) ∧ Signs.prior d=priorWord z D ∧
    Signs.target d=targetWord z D ∧ Signs.actual d u=outcome K z T ∧
    ∀ j, j=0 ∨ sampled (info z)=j ∧ Mesh.Trial.Paid (dimension z) (width z)
      (factor z) (rule z) (threshold z) (u=1) (projection K z T) → Signs.count d j u := by
  obtain ⟨A,B,a,c,rfl⟩ := p
  have y : Mesh.Trial.Map (dimension z) (width z) (factor z) (rule z) (threshold z)
      True (projection K z R) (projection K z A) := by simpa only [maps,eq_self] using a
  have n : Mesh.Trial.Map (dimension z) (width z) (factor z) (rule z) (threshold z)
      False (projection K z R) (projection K z B) := by
    simpa only [maps,ne_of_lt (show (0:N M)<1 from IU823FO.next 0)] using c
  have q := random_projection r K z
  refine ⟨?_,?_,?_,Mesh.Trial.actual (ruleIn z) l q y n b,
    fun _ => Mesh.Trial.counted (ruleIn z) l q y n b⟩ <;>
    simp only [entry,Signs.record,Signs.sampled,Signs.prior,Signs.target,lo_cp,hi_cp]

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

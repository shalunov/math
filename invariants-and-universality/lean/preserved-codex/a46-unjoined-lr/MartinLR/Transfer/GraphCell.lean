import MartinLR.Transfer.Recovered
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

def dimension (z : N M) := tally (region z) (width z)
def projection (K : Real M) (z : N M) := Register.extract K (region z) (width z)
def densityAt (z u : N M) :=
  Mesh.density (u=1) (Block.portion (rule z) (threshold z))
    (Mesh.count (width z) (dimension z)) (factor z)

def cell (K : Real M) (z u k : N M) (X Y : Real M) :=
  if threshold z=0 then
    Mesh.pack (width z+k) (projection K z X) (dimension z) =
      Mesh.pack (width z+k) (projection K z Y) (dimension z)
  else Mesh.AtMesh (dimension z) (width z) (densityAt z u)
    (projection K z X) (projection K z Y) k

def maps (K : Real M) (z u : N M) (X Y : Real M) :=
  Mesh.Trial.Map (dimension z) (width z) (factor z) (rule z) (threshold z) (u=1)
    (projection K z X) (projection K z Y)

theorem maps_iff : maps K z u T U ↔ ∀ k, cell K z u k T U := by
  unfold maps Mesh.Trial.Map cell
  split
  · exact ⟨fun h _ => Mesh.packed _ h,Mesh.recognize⟩
  rfl

theorem Recovered.accept {A : Move M} {δ : Fn M} (v : Recovered δ A U z u) (K T : Real M) :
    maps K z u T U ↔ A.Accept K δ T U := by
  simp only [maps,dimension,projection,v.area,v.size,v.rate,v.table,v.level,←v.sign]
  rfl

theorem regionD (z : N M) : LocalPred M (region z) :=
  fun i => (i.lt (Num.const _)).and (((Num.const _).look i).eq (Num.const _))

def radius (K : Real M) (z k : N M) :=
  pullUse K (region z) (width z) (cp (dimension z) (width z+k))

theorem cell_local (h : Agree T T' (radius K z k)) (b : Agree U R₀ (radius K z k))
    (g : cell K z u k T U) : cell K z u k T' R₀ := by
  have p := pull K (regionD z) (width z) (cp (dimension z) (width z+k)) h
  have q := pull K (regionD z) (width z) (cp (dimension z) (width z+k)) b
  unfold cell projection at g ⊢
  split at g
  next e => rwa [ite_eq_left e,←Mesh.local_pack p,←Mesh.local_pack q]
  next e => rw [ite_eq_right e];exact Mesh.keep p q g

theorem widthPC (t : Computes o a) : Computes o (fun i => width (a i)) :=
  t.right.right.left

theorem dimensionPC (t : Computes o a) : Computes o (fun i => dimension (a i)) :=
  tallyPC (T:=fun i => region (a i)) (decodePC t.left) (widthPC t)

theorem radiusPC (v : Computes o (IU823FO.bit K)) (t : Computes o a) (b' : Computes o b) :
    Computes o (fun i => radius K (a i) (b i)) := by
  let n := widthPC t
  let w := (dimensionPC t).pair (n.add b')
  apply Computes.succ
  apply MartinLR.Weighted.sigmaPC
    (F:=fun z i => cp (Register.row K (region (a z)) (width (a z)) (lo i)) (hi i)) w
  exact (Register.rowPC v ((decodePC t.left).pre ident.left) (n.ap ident.left)
    ident.right.left).pair ident.right.right

theorem ratePC (t : Computes o a) (s : Computes o b) :
    Test.PC2 o (fun i => densityAt (a i) (b i)) := by
  let p := Mesh.portionPC (decodeRulePC t.right.right.right.right.right.left)
    t.right.right.right.right.left
  let h := Mesh.countPC (widthPC t) (dimensionPC t)
  let b' := t.right.right.right.left
  apply ((Check.eq (s.ap ident.left) (kon 1)).choose
    (Mesh.upPC p h b') (Mesh.downPC p h b')).cong
  intro i
  unfold densityAt Mesh.density
  dsimp only
  split <;> rfl

end Slots
end Book
end Visits
end MartinLR.Transfer

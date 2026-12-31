import MartinLR.Transfer.SwapMass
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}

def mean (K : Real M) (U : N M → Prop) (n m : N M) (F : Real M → N M) (T : Real M) :=
  sigma (Mesh.count m (tally U n)) (fun i => F (put K U n m i T))

theorem meanD (K : Real M) (d : LocalPred M U) (n m : N M) (t : Measured F) :
    Measured (mean K U n m F) :=
  fun {_ _ X} x => sigmaD (F:=fun z i => F (put K U n m i (X z))) (Num.const _)
    (t (putD K d n m (Num.norm (V.last _)) x.up))

theorem meanW (K : Real M) (d : LocalPred M U) (n m : N M) (t : Measured F) (e : Window k F) :
    Window k (mean K U n m F) := by
  intro x y a
  have h (T) : Inside (fun i => F (put K U n m i T)) :=
    graph_exists (t (putD K d n m (Num.norm (V.root M)) (RV.const _)))
  apply sigma_eq (h x) (h y)
  intro i _
  apply e
  intro j b
  rw [put,put,write_bit K d,write_bit K d,a j b]

theorem mean_mass (v : Full K) (d : LocalPred M U) (c : Coins k)
    (a : cp n m≤c.width) (t : Measured F) (e : Window c.width F) :
    Energy.mass c (mean K U n m F)=Mesh.count m (tally U n)*Energy.mass c F := by
  have r := free v d a (P:=fun _ => True) (fun _ _ _ _ _ => trivial)
  have u : Inside (fun j => F (Energy.point c j)) :=
    graph_exists (t (pointD c (Num.norm (V.root M))))
  have f : (fun j => mean K U n m F (Energy.point c j))=
      fun j => sigma (Mesh.count m (tally U n))
        (fun i => F (Energy.point c (write K U n m c i j))) := by
    funext j
    unfold mean
    apply congrArg (sigma _)
    funext i
    exact (e _ _ (point_eq c _)).symm
  rw [Energy.mass,f]
  exact free_average r u

def replace (K : Real M) (U : N M → Prop) (n : N M) (R T : Real M) :=
  tape (fun i => if U (lo i) ∧ lo i<n then IU823FO.bit R (cp (place K U n (lo i)) (hi i))
    else IU823FO.bit T i)

theorem replaceD (K : Real M) (d : LocalPred M U) (n : N M) (r : RV A X') (t : RV A Y') :
    RV A (fun z => replace K U n (X' z) (Y' z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond ((d i.lo).and (i.lo.lt (Num.const _)))
    (IU821FO.bitD r.up (((FnV.fixed (placeIn K d n)).call i.lo).cp i.hi))
    (IU821FO.bitD t.up i))

theorem replace_bit (K : Real M) (d : LocalPred M U) (n : N M) (R T : Real M) (i : N M) :
    IU823FO.bit (replace K U n R T) i =
      if U (lo i) ∧ lo i<n then IU823FO.bit R (cp (place K U n (lo i)) (hi i))
      else IU823FO.bit T i := by
  let j := Num.norm (V.root M)
  have u : Inside (fun i => if U (lo i) ∧ lo i<n then IU823FO.bit R (cp (place K U n (lo i)) (hi i))
    else IU823FO.bit T i) :=
    graph_exists (Num.cond ((d j.lo).and (j.lo.lt (Num.const _)))
      (IU821FO.bitD (RV.const _) (((FnV.fixed (placeIn K d n)).call j.lo).cp j.hi))
      (IU821FO.bitD (RV.const _) j))
  rw [replace,u.bit_tape]
  split <;> exact bit_bool _ _

theorem assigned (v : Full K) (d : LocalPred M U) (n : N M) (R T : Real M) :
    Mesh.Same (tally U n) (extract K U n (replace K U n R T)) R := by
  intro i b
  apply Real.by_bit
  intro j
  obtain ⟨u,w,e⟩ := locate v d b
  rw [lane_bit,lane_bit,extract_bit K d,lo_cp,hi_cp,replace_bit K d,lo_cp,hi_cp,ite_eq_left ⟨u,w⟩,e]

theorem prefix_write (v : Full K) (d : LocalPred M U) (e : k≤m)
    (n : N M) (R T : Real M) :
    Agree (put K U n m (Mesh.pack m R (tally U n)) T) (replace K U n R T) k := by
  intro i a
  have h : hi i<m := tll (llt (ll (cpR _ _) (.inl (full_pair i))) a) e
  rw [put,write_bit K d,replace_bit K d]
  by_cases g : U (lo i) ∧ lo i<n
  · rw [ite_eq_left (show range U n m i from ⟨g.1,g.2,h⟩),ite_eq_left g,
      array_bit (bounded v d g.1 g.2) h]
  rw [ite_eq_right (show ¬range U n m i from fun z => g ⟨z.1,z.2.1⟩),ite_eq_right g]

end Register
end MartinLR.Transfer

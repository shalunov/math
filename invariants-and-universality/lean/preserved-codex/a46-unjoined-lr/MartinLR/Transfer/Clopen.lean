import MartinLR.Transfer.Affine

/-! Finite effective constraints on the three arrays. -/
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



namespace PathClass
open RR.Internal.Cubical
variable {d f g o : Fn M} {P : N M → Real M → Prop} {x : Real M}
  {Y : N M → Real M}

theorem of_constraints (c : Computes (bit x) d)
    (u : ∀ i, Local (d i) (P i))
    (p : Check (bit x) (fun z => P (lo z) (sample (hi z)))) :
    PathClass x (fun y => ∀ i, P i y) := by
  obtain ⟨V,⟨a,b,e⟩,g⟩ := emit_decidable c (A:=fun i y => ¬ P i y)
    (fun i y z h t r => t (u i z y (fun k l => (h k l).symm) r)) p.neg
    (P:=fun _ i => i=i) (Check.eq ident.right ident.right)
  obtain ⟨T,k,l⟩ := FirstJump.RecoveryInternal.enum_tree b e
  refine ⟨T,k,fun r => ?_⟩
  rw [←l]; dsimp only; rw [g]
  exact ⟨fun a ⟨i,_,v⟩ => v (a i),fun no i => not_not.mp fun v => no ⟨i,rfl,v⟩⟩

theorem rank_access (v : Accessible o Y) (l : Computes o f) :
    Computes o (fun i => rank (Y i) (f i)) := by
  apply (rankPC (v.cylinder l) l).cong
  intro i
  exact (rank_agree (agreeCyl (sample_mem (Cyl (Y i) (f i))))).symm

theorem row_access (v : Accessible o Y) (l : Computes o f) :
    Accessible o (fun i => lane (f i) (Y i)) := by
  simpa only [Accessible,lane_bit,lo_cp,hi_cp] using
    (Computes.ap v (ident.left.pair ((l.ap ident.left).pair ident.right)))

theorem stream_access (v : Accessible o Y) (l : Computes o f) (u : Computes o g) :
    Accessible o (fun i => Affine.stream g (Y i) (f i)) := by
  simpa only [Accessible,Affine.stream_bit u.1,lo_cp,hi_cp] using
    (Computes.ap v (ident.left.pair (u.ap ((l.ap ident.left).pair ident.right).succ)))

end PathClass
namespace Affine
open RR.Internal.Cubical PathClass
variable {d k f w g a b c o : Fn M} {x : Real M} {X : N M → Real M}

def Constraint (k : Fn M) (l : N M) (u : Real M) : Prop :=
  let j := lo l
  let n := hi l
  Cell (factor j) (rank (lane j (evenPart (oddPart u))) n)
    (rank (stream k (evenPart u) j) n) (rank (lane j (oddPart (oddPart u))) n) (pow n)
def useAt (k : Fn M) (l : N M) := ev (ev (plus l (k (S l))))

theorem use_pc (u : Computes o k) : Computes o (useAt k) := by
  have e := ident.add (u.ap ident.succ)
  exact (e.add e).add (e.add e)

theorem constraints_local (u : Inside k) (inc : ∀ i j, i < j → k i < k j)
    (l : N M) : Local (useAt k l) (Constraint k l) := by
  intro a b h g
  obtain ⟨v,t⟩ := split_agree (n:=ev (plus l (k (S l)))) h
  obtain ⟨y,z⟩ := split_agree t
  have q : cp (lo l) (hi l) ≤ plus l (k (S l)) := by rw [full_pair]; exact leP _ _
  have w : Agree (stream k (evenPart a) (lo l)) (stream k (evenPart b) (lo l)) (hi l) := by
    intro i r
    rw [stream_bit u,stream_bit u]
    have d := cp_lt (strictR (lo l) r)
    rw [full_pair] at d
    exact v _ (tll (inc _ _ (ltS.mpr (Sle.mpr d)))
      (ll (leQ _ _) (leP _ _)))
  unfold Constraint at g ⊢
  dsimp only
  rwa [←rank_agree (lane_agree _ q y),←rank_agree w,←rank_agree (lane_agree _ q z)]

theorem cellPC (p : Computes o d) (q : Computes o a) (r : Computes o w)
    (t : Computes o b) (z : Computes o c) :
    Check o (fun i => Cell (d i) (a i) (w i) (b i) (c i)) := by
  have v := (Check.lt (kon 0) t).both
    (Check.le ((multPC p t).add r) (multPC (p.add (kon 1)) (q.add (kon 1)))).neg
  have g := (Check.lt t.succ z).both
    (Check.le (multPC (p.add (kon 1)) q) (((multPC p (t.add (kon 1))).add r).add (kon 1))).neg
  exact (v.neg.both g.neg).congr fun _ =>
    ⟨fun h => ⟨fun l => not_not.mp fun e => h.1 ⟨l,e⟩,
      fun l => not_not.mp fun e => h.2 ⟨l,e⟩⟩,
      fun h => ⟨fun a => a.2 (h.1 a.1),fun a => a.2 (h.2 a.1)⟩⟩

theorem constraintPC (u : Computes o k) :
    Check o (fun z => Constraint k (lo z) (sample (hi z))) := by
  have t := sampleAccess (ident.right (o:=o))
  have j := ident.left.left (o:=o)
  have n := ident.left.right (o:=o)
  exact cellPC (shiftPC (kon 1) j.succ.succ)
    (rank_access (row_access t.odd.even j) n)
    (rank_access (stream_access t.even j u) n)
    (rank_access (row_access t.odd.odd j) n) (shiftPC (kon 1) n)

/-- The entire clipped graph has one effective tree over d. The
operand k is the strictly increasing sequence of tape positions. -/
theorem effective (u : Computes (bit x) k) (inc : ∀ i j, i < j → k i < k j) :
    Pool.GraphClass x (graph k) := by
  have h := of_constraints (P:=Constraint k) (use_pc u)
    (constraints_local u.1 inc) (constraintPC u)
  unfold Pool.GraphClass Pool.JointClass
  have e : (fun y => ∀ i, Constraint k i y) = (fun y => graph k (evenPart y)
      (evenPart (oddPart y)) (oddPart (oddPart y))) := by
    funext y
    apply propext
    exact ⟨fun p j n => by simpa only [Constraint,lo_cp,hi_cp] using p (cp j n),
      fun p i => p (lo i) (hi i)⟩
  rwa [e] at h

end Affine
end MartinLR.Transfer

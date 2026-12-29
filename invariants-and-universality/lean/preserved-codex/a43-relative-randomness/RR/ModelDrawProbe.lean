import RR.ModelBuffer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Trial
variable (c : Coins m)
variable {R X : N M → Real M → Real M}

def address (j i : N M) := cp 1 (cp (cp 0 i) (bit (sample (look c.list j)) i))
def Sees (j : N M) (x : Real M) := ∀ i, i < c.width → bit x (address c j i) = 1

theorem addressPC (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Computes (Null M) (fun i => address c (a i) (b i)) :=
  (kon _).pair (((kon _).pair v).pair (samplePC ((kon _).look u) v))

theorem sees_test (u : Produces X) (d : Computes (Null M) a) :
    Test (fun i x => Sees c (a i) (X i x)) :=
  Test.every (F:=fun i j x => bit (X i x) (address c (a i) j) = 1)
    (u.get ident.left (addressPC c (d.ap ident.left) ident.right)) (kon _)

theorem sees_draw (j : N M) (l : j < m) (x y : Real M) :
    Sees c j (buffer x y) ↔ c.draw y = j := by
  change _ ↔ Grid.digit c (lane 0 y) = j
  rw [Grid.draw_design l]
  unfold Sees Agree
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [buffer_bit,address,lo_cp,ite_eq_right nz,hi_cp,graph_spec,lo_cp,hi_cp,lane_bit,eq_comm]

variable (p q : Op M)

def atChild (n w i : N M) (r x : Real M) :=
  applyAt q i (readRow r (cp n (Engine.node i w)) (descend i x))

def wins (n w k j : N M) (r x : Real M) :=
  j < m ∧ Sees c j x ∧ S (plus (five m) j) ≤
    tally (fun i => bit (atChild q n w i r x) k = 1) (eight m)

def says (n w k : N M) (r x : Real M) :=
  (n = 0 ∧ bit (applyAt p w (lane 0 x)) k = 1) ∨
  (n ≠ 0 ∧ ∃ j, wins c q (pred n) w k j r x)

theorem wins_test (r : Produces R) (x : Produces X)
    (u : Computes (Null M) a) (v : Computes (Null M) b)
    (s : Computes (Null M) d) (t : Computes (Null M) f) :
    Test (fun i y => wins c q (a i) (b i) (d i) (f i) (R i y) (X i y)) := by
  apply (test_check (Check.lt t (kon m))).both
  apply (sees_test c x t).both
  let F := fun i j y => bit (atChild q (a i) (b i) j (R i y) (X i y)) (d i) = 1
  apply Test.vote (F:=F) _ (kon _) ((kon _).add t).succ
  have b' := (ident.right.pair (v.ap ident.left)).succ
  have g := (r.pre ident.left).read ((u.ap ident.left).pair b')
    (descend_produces (x.pre ident.left) ident.right)
  exact (g.op q ident.right).get ident (s.ap ident.left)

theorem says_test (r : Produces R) (x : Produces X)
    (u : Computes (Null M) a) (v : Computes (Null M) b) (s : Computes (Null M) d) :
    Test (fun i y => says c p q (a i) (b i) (d i) (R i y) (X i y)) := by
  have h := Check.eq u (kon 0)
  apply Test.either ((test_check h).both (((lane_produces x 0).op p v).get ident s))
  apply (test_check h.neg).both
  apply Test.ex (F:=fun i j y => wins c q (pred (a i)) (b i) (d i) j (R i y) (X i y))
  exact wins_test c q (r.pre ident.left) (x.pre ident.left) (u.ap ident.left).prev
    (v.ap ident.left) (s.ap ident.left) ident.right

end Trial

end Shift
end Lottery
end Listing
end RR.Internal

import MartinLR.Grid.FinalLeaf
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 330000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes RR.Internal.Cubical MartinLR.Hyp FirstJump.Minima.Internal
variable {o A' B R : Fn M} {K U Z w Y : Real M} {r : N M}

def single (i : N M) := tab 1 (fun _ => i)
def origin (M : Model.{u}) : N M :=
  cp 1 (cp (single 0) (cp 0 (cp 0 (cp 0 (cp (cp (node 0 0 0 0 0) 0) 0)))))

def power (r x : N M) := limitExp (dep (recent x)) r
def root (r x : N M) :=
  node 0 r (dep (recent x)) (addr (recent x)) (S (3*power r x))
def prepare (r x : N M) :=
  cp (lo x) (cp (ledger x) (cp (support x) (cp (previous x) (cp (power r x) (transcript x)))))
def finish (i x : N M) :=
  cp (lo x) (cp (concat (ledger x) (single i)) (hi (hi x)))

def cycle (F R : Fn M) (i x : N M) :=
  finish i (F (cp (root (R i) x) (prepare (R i) x)))

def series (F R : Fn M) := iter (origin M) (cycle F R)

theorem singlePC (i : Computes o f) : Computes o (fun z => single (f z)) :=
  Computes.tab (r:=fun z _ => f z) (kon 1) (i.ap ident.left)

theorem recentPC (x : Computes o f) : Computes o (fun z => recent (f z)) :=
  x.right.right.right.right.right.left.left

theorem powerPC' (r : Computes o R) (x : Computes o f) :
    Computes o (fun z => power (R z) (f z)) :=
  (recentPC x).right.right.left.add (mulPC (kon 3) r)

theorem rootPC (r : Computes o R) (x : Computes o f) :
    Computes o (fun z => root (R z) (f z)) :=
  nodePC (kon 0) r (recentPC x).right.right.left (recentPC x).right.right.right.left
    (mulPC (kon 3) (powerPC' r x)).succ

theorem preparePC (r : Computes o R) (x : Computes o f) :
    Computes o (fun z => prepare (R z) (f z)) :=
  x.left.pair (x.right.left.pair (x.right.right.left.pair (x.right.right.right.left.pair
    ((powerPC' r x).pair x.right.right.right.right.right))))

theorem finishPC (i : Computes o f) (x : Computes o g) :
    Computes o (fun z => finish (f z) (g z)) :=
  x.left.pair ((concatPC x.right.left (singlePC i)).pair x.right.right)

theorem cyclePC (u : Computes o f) (r : Computes o R) (i : Computes o A') (x : Computes o B) :
    Computes o (fun z => cycle f R (A' z) (B z)) :=
  finishPC i (u.ap ((rootPC (r.ap i) x).pair (preparePC (r.ap i) x)))

theorem seriesPC (u : Computes o f) (r : Computes o R) : Computes o (series f R) :=
  Computes.loop (s:=fun _ => cycle f R) ident (kon _) (cyclePC u r ident.right.left ident.right.right)

theorem cycleD (u : Computes o f) (r : Computes o R) : Step (cycle f R) := by
  intro Γ A I X i x
  have z := (FnV.fixed (cyclePC u r ident.left ident.right).1).call (i.cp x)
  simp only [lo_cp,hi_cp] at z
  exact z

theorem series_zero (u : Computes o f) (r : Computes o R) :
    series f R 0 = origin M := iter_zero _ (cycleD u r)
theorem series_s (u : Computes o f) (r : Computes o R) (i) :
    series f R (S i) = cycle f R i (series f R i) := iter_succ _ (cycleD u r) _

theorem single_eq (r x : N M) : contains (single r) x ↔ r = x := by
  unfold contains single
  rw [lo_tab]
  constructor
  · rintro ⟨j,h,v⟩
    rw [look_tab (inside_const r) h] at v
    exact v
  exact fun e => ⟨0,one_pos,(look_tab (inside_const _) one_pos).trans e⟩
theorem reserved (i x r : N M) : saved r (finish i x) ↔ saved r x ∨ i = r := by
  change contains (ledger (finish i x)) r ↔ _
  rw [show ledger (finish i x) = concat (ledger x) (single i) by simp only [ledger,finish,lo_cp,hi_cp],
    contains_concat,single_eq]
  rfl
theorem recent_finish (i x : N M) : recent (finish i x) = recent x := by
  simp only [recent,transcript,finish,hi_cp]
theorem origin_ends (Z : Real M) : Ends Z (recent (origin M)) := by
  simp only [Ends,dep,addr,recent,transcript,origin,node,lo_cp,hi_cp]
  exact (iter_zero _ (rank_step Z)).symm
theorem root_ends (a : Ends Z (recent x)) (r) : Ends Z (root r x) := by
  simp only [Ends,root,node,dep,addr,lo_cp,hi_cp]
  exact a
theorem height_eq (x r : N M) :
    pow (height (root r x)) = 2*pow (power r x)*pow (power r x)*pow (power r x) := by
  simp only [height,root,node,hi_cp]
  rw [twoS,show 3*power r x = power r x + power r x + power r x by grind,powPlus,powPlus]
  grind
end Schedule.Walk

end MartinLR.Grid

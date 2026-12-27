import IU881HistoryFork
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

structure HistoryData (M : Model.{u}) where
  G : M.obj
  B : M.obj
  μ : M.obj
  p : Real M
  m : NativeFair M μ
  e : obstructs p G B

variable (d : HistoryData M)

def atWord (a : N M) : PriceData M := ⟨d.G,d.B,d.μ,a,d.p,d.m,d.e⟩

def historyQ (a : N M) (y : Real M) := limitPrice M d.G d.B d.μ a y

def observes (x : Real M) := observation M d.G d.B x

theorem history_cut (a : N M) (y : Real M) : M.mem (historyQ d a y) (NumberCuts M) :=
  limit_cut _ _ _ _ _

theorem history_bound (a : N M) (y : Real M) : M.sub (historyQ d a y) (CutOne M) :=
  limit_bound d.m d.e _ _

theorem historyV (v : Num A i) (u : RV A y) :
    V A (fun t => historyQ d (i t) (y t)) := limitPriceV _ _ _ v u

def forkAt (a : N M) (y : Real M) :=
  historyQ d a y = CutAdd M (historyQ d (extend a 0) y) (historyQ d (extend a 1) y)

theorem transfer_mesh (_l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (z : M.mem Z (NumberCuts M)) {m : N M} (u : M.sub L (CutAdd M Z (mesh (S m))))
    (v : M.sub Z (CutAdd M R (mesh (S m)))) : M.sub L (CutAdd M R (mesh m)) := by
  have b := mesh_mem (S m)
  have o := subChain u (cut_add_mono z b (cutAdd_mem r b) b v (subId _))
  rw [cut_add_assoc r b b,mesh_half] at o
  exact o

theorem combine_mesh (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (t : M.mem T (NumberCuts M)) (u : M.mem U (NumberCuts M)) {m : N M}
    (a : M.sub L (CutAdd M T (mesh (S m)))) (b : M.sub R (CutAdd M U (mesh (S m)))) :
    M.sub (CutAdd M L R) (CutAdd M (CutAdd M T U) (mesh m)) := by
  have z := mesh_mem (S m)
  have w := cut_add_mono l r (cutAdd_mem t z) (cutAdd_mem u z) a b
  rwa [cut_add_rotate_four t z u z,mesh_half] at w

theorem history_limit (h : Level n a)
    (t : ∀ w, tendsToCut M (priceOn M d.G d.B d.μ w (observes d x))
      (historyQ d w (observes d x))) : forkAt d a (observes d x) := by
  let f := fun w => priceOn M d.G d.B d.μ w (observes d x)
  let Q := fun w => historyQ d w (observes d x)
  have g (w j) : M.mem (f w j) (NumberCuts M) := ratio_cut _ _ _
  have c (w) : M.mem (Q w) (NumberCuts M) := history_cut d w _
  have r (w m) : ∃ i, ∀ j, i ≤ j → closeCuts M (Q w) (f w j) (mesh m) := by
    have y : rawPrice (atWord d w) x.v = Q w := by rw [rawPrice,view_eq]; rfl
    rw [← y]
    exact eventual_grid (atWord d w) (by rw [y]; exact t w) (g w) m
  let b := extend a 0
  let l := extend a 1
  have p (m) : closeCuts M (Q a) (CutAdd M (Q b) (Q l)) (mesh m) := by
    obtain ⟨i,r0⟩ := r a (S m)
    obtain ⟨j,r1⟩ := r b (S (S m))
    obtain ⟨k,r2⟩ := r l (S (S m))
    let w := plus i (plus j k)
    have u := r0 w (leP _ _)
    have v := r1 w (ll (leP _ _) (leQ _ _))
    have z := r2 w (ll (leQ _ _) (leQ _ _))
    have e : f a w = CutAdd M (f b w) (f l w) := history_prediction d.m d.e _ h
    have left := combine_mesh (c b) (c l) (g b w) (g l w) v.1 z.1
    have right := combine_mesh (g b w) (g l w) (c b) (c l) v.2 z.2
    rw [← e] at left right
    have add := cutAdd_mem (c b) (c l)
    exact ⟨transfer_mesh (c a) add (g a w) u.1 right,transfer_mesh add (c a) (g a w) left u.2⟩
  have add := cutAdd_mem (c b) (c l)
  exact eqSub (mesh_close (c a) add fun m => (p m).1) (mesh_close add (c a) fun m => (p m).2)

end IU881.Freeze

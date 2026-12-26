import IU641Reduction

/-! The data chosen at each refinement are finite words over the
model's own natural numbers. No dependent choice of reals is needed. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}


def bits (w : N M) (i : N M) := if i < lo w then look w i else 0
def point (w : N M) := unpack M (tape (bits w)).v
theorem pointV {w : Γ → N M} (h : Num A w) : V A (fun t => point (w t)) := by
  unfold point
  apply unpackV
  apply RV.v
  apply FnV.tape
  unfold FnV bits
  fw

theorem point_mem (w : N M) : M.mem (point w) (grid M) := unpack_grid _ _

theorem point_bit (w i j : N M) :
    digit M (point w) i j ↔ cp i j < lo w ∧ look w (cp i j) ≠ 0 := by
  have a : Inside (bits w) := graph_exists (by unfold bits; fw)
  rw [point,unpack_bit,a.spec.2,bits]
  split
  next h => exact (and_iff_right h).symm
  next h => exact iff_of_false (fun g => g rfl) (fun t => h t.1)

theorem approx (M : Model.{u}) (x : M.obj) (a : N M) :
    ∃ w, Square M x (point w) a := by
  obtain ⟨w,h,e⟩ := code_box M x (cp a a)
  refine ⟨w,?_⟩
  intro i j hi hj
  have c := tll (cp_lt (tll (strictR _ hj) (monoL _ (le_of_lt hi)))) h
  rw [point_bit,and_iff_right c]
  exact e _ _ c

theorem patch (u v k : N M) : ∃ w, point w = splice M (point u) (point v) k := by
  let m := plus (lo u) (lo v)
  let x := splice M (point u) (point v) k
  let f (i : N M) := if M.mem i.v (pack M x) then (1 : N M) else 0
  have hf : Inside f := graph_exists (by unfold f; fd)
  refine ⟨tab m f,Bands.grid_bits (point_mem _) (splice_grid (point_mem _) (point_mem _) _) ?_⟩
  intro i j
  rw [point_bit,lo_tab]
  rcases split_lt (cp i j) m with l|l
  · rw [and_iff_right l,look_tab hf l]
    unfold f; rw [pack_bit]
    change (if digit M x i j then (1 : N M) else 0) ≠ 0 ↔ digit M x i j
    by_cases e : digit M x i j <;> simp [e,nz]
  · apply iff_of_false (fun p => nlt l p.1)
    rw [digit,seq_read (splice_seq _ _ _ _)]
    split
    · exact fun t => nlt (ll (leP _ _) l) ((point_bit u i j).mp t).1
    · exact fun t => nlt (ll (leQ _ _) l) ((point_bit v i j).mp t).1

def at3 (m i : N M) :=
  if i = 0 then lo m else if i = S 0 then lo (hi m) else hi (hi m)

theorem encode3 {f : N M → M.obj} (h : ∀ i, ∃ w, point w = f i) :
    ∃ m, ∀ i, i < threeN M → point (at3 m i) = f i := by
  obtain ⟨u,hu⟩ := h 0
  obtain ⟨v,hv⟩ := h (S 0)
  obtain ⟨w,hw⟩ := h (S (S 0))
  refine ⟨cp u (cp v w),?_⟩
  intro i hi
  rcases cases3 hi with rfl|rfl|rfl
  · rw [at3,ite_eq_left rfl,lo_cp,hu]
  · rw [at3,ite_eq_right (sn _),ite_eq_left rfl,hi_cp,lo_cp,hv]
  · rw [at3,ite_eq_right (sn _),ite_eq_right (ne_of_lt (next _)).symm,hi_cp,hi_cp,hw]

def index (k l d a u m : N M) := cp k (cp l (cp d (cp a (cp u m))))
def K (p : N M) := lo p
def L (p : N M) := lo (hi p)
def depth (p : N M) := lo (hi (hi p))
def rad (p : N M) := lo (hi (hi (hi p)))
def hub (p : N M) := point (lo (hi (hi (hi (hi p)))))
def mask (p i : N M) := point (at3 (hi (hi (hi (hi (hi p))))) i)
def front (p : N M) (x : M.obj) (i : N M) := splice M (mask p i) x (K p)
def Cone (p : N M) (x : M.obj) := M.mem x (grid M) ∧ Square M (hub p) x (rad p)

theorem hub_mem (p : N M) : Cone p (hub p) := ⟨point_mem _,sq_self _ _ _⟩
theorem front_mem (p : N M) (h : M.mem x (grid M)) (i : N M) :
    M.mem (front p x i) (grid M) := splice_grid (point_mem _) h _

theorem hubV {p : Γ → N M} (hp : Num A p) : V A (fun t => hub (p t)) := by
  unfold hub; apply pointV; fd
theorem maskV {p i : Γ → N M} (hp : Num A p) (hi : Num A i) :
    V A (fun t => mask (p t) (i t)) := by
  unfold mask at3; apply pointV; fd
theorem frontV {p i : Γ → N M} {x : Γ → M.obj}
    (hp : Num A p) (hx : V A x) (hi : Num A i) : V A (fun t => front (p t) (x t) (i t)) :=
  spliceV (maskV hp hi) hx hp.lo
theorem coneD {p : Γ → N M} {x : Γ → M.obj} (hp : Num A p) (hx : V A x) :
    D A (fun t => Cone (p t) (x t)) := by
  unfold Cone Square digit rad
  repeat' first | with_reducible apply hubV | fo2

end Trio
end IU641.FO

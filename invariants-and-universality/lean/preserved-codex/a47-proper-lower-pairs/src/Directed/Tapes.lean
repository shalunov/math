import Directed.Exact
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/-- Pair of independent fair inputs from one fair tape. -/
def fstTape (X : Real M) := tape (fun i => bit X (ev i))
def sndTape (X : Real M) := tape (fun i => bit X (S (ev i)))

theorem fstD (u : RV A x) : RV A (fun w => fstTape (x w)) := by
  apply FnV.tape
  let n := Num.norm (V.last A)
  exact bitD u.up (n.add n)

theorem sndD (u : RV A x) : RV A (fun w => sndTape (x w)) := by
  apply FnV.tape
  let n := Num.norm (V.last A)
  exact bitD u.up (n.add n).s

theorem fst_join (X Y : Real M) : fstTape (join X Y) = X := by
  unfold fstTape
  exact Real.by_bit (fun i => by
    rw [show (fun i => bit (join X Y) (ev i)) = bit X from funext fun j => (join_spec X Y j).1,
      (bitIn X).bit_tape,bit_bool])

theorem snd_join (X Y : Real M) : sndTape (join X Y) = Y := by
  unfold sndTape
  exact Real.by_bit (fun i => by
    rw [show (fun i => bit (join X Y) (S (ev i))) = bit Y from funext fun j => (join_spec X Y j).2,
      (bitIn Y).bit_tape,bit_bool])

def token (n : N M) := tape (fun k => if k = n then 1 else 0)

theorem tokenD (u : Num A p) : RV A (fun w => token (p w)) := by
  apply FnV.tape
  exact Num.cond ((Num.norm (V.last A)).eq u.up) (Num.const _) (Num.const _)

theorem token_bit (n i : N M) : bit (token n) i = 1 ↔ i = n := by
  have t : Inside (M:=M) (fun k => if k = n then 1 else 0) := graph_exists
    (Num.cond ((Num.norm (V.root M)).eq (Num.const _)) (Num.const _) (Num.const _))
  rw [token,t.bit_tape]
  by_cases g : i = n <;> simp [g,Ne.symm nz]

def index (X : Real M) := minim (fun i => bit X i = 1)

theorem indexD (u : RV A x) : Num A (fun w => index (x w)) :=
  minD (P:=fun w i => bit (x w) i = 1)
    ((bitD u.up (Num.norm (V.last _))).eq (Num.const _))

theorem index_at (g : InCyl X (Cyl (token n) (S n))) : index X = n := by
  have a := agreeCyl g
  have m : bit X n = 1 := (a n (next _)).symm.trans ((token_bit n _).mpr rfl)
  apply Machine.Smallest.eq (min_spec (P:=fun k => bit X k = 1)
    (fun k => (bitD (RV.const _) k).eq (Num.const _)) ⟨n,m⟩)
  refine ⟨m,fun i l t => ne_of_lt l ?_⟩
  exact (token_bit n i).mp ((a i (ltS.mpr (le_of_lt l))).trans t)

theorem index_token (n : N M) : index (token n) = n := index_at (own _ _)

/-- Every output index has positive probability. In particular countable
index mixing can be implemented on one internal fair tape. -/
theorem index_hit {F : Real M → Prop} (v : AE F) (n : N M) : ∃ X, index X = n ∧ F X := by
  apply Classical.byContradiction
  intro g
  let U := fun x => InCyl x (Cyl (token n) (S n))
  have d : Region M U := fun x => inCylD x (Num.const _)
  have l : Local (S n) U := fun _ _ a u => u.transfer
    (a.mono (by rw [Cyl,lo_tab];exact refl _))
  have e : size U (S n) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (token n) (S n))
    intro k
    constructor
    · rintro ⟨x,rfl,h⟩
      exact (cyl_eq (agreeCyl h)).symm
    rintro rfl
    exact ⟨_,rfl,own _ _⟩
  have p : Thin U (S (S n)) := (v _).sub fun x t f => g ⟨x,index_at t,f⟩
  have b := clopen_price d l p
  rw [e,stretch_s] at b
  exact nlt b (show pow (S n) < ev (pow (S n)) from
    by simpa only [p0,ev] using strictR (pow (S n)) (pow_pos (S n)))

def Report.pack (r : Report M) :=
  join r.base (join r.root (join r.chart
    (join (token (cp r.first r.second)) (join r.left r.right))))

theorem pack_inj {a b : Report M} (h : a.pack = b.pack) : a = b := by
  cases a; cases b
  obtain ⟨rfl,h⟩ := join_inj h
  obtain ⟨rfl,h⟩ := join_inj h
  obtain ⟨rfl,h⟩ := join_inj h
  obtain ⟨t,h⟩ := join_inj h
  have v := congrArg index t
  rw [index_token,index_token] at v
  obtain ⟨rfl,rfl⟩ := cp_inj v
  obtain ⟨rfl,rfl⟩ := join_inj h
  rfl
end Directed

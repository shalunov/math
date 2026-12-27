import IU891Select

/-! An internal selection on any set of rows. Positions outside this
set are filled from an independent second tape, so no surjectivity
or extension to a permutation of the source rows is needed. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def RowSet (D₀ : N M → Prop) :=
  ∀ {Δ : Type u} {G : Ctx M Δ} {v : Δ → N M}, Num G v → D G (fun z => D₀ (v z))

def OneEvent (P : Real M → Prop) :=
  ∀ {Δ : Type u} {G : Ctx M Δ} {v : Δ → Real M}, RV G v → D G (fun z => P (v z))

def OnRows (D₀ : N M → Prop) (σ : Fn M) :=
  ∀ i j, D₀ i → D₀ j → σ i = σ j → i = j

def wiringAt (D₀ : N M → Prop) (σ : Fn M) (n : N M) :=
  if D₀ (lo n) then ev (addresses σ n) else S (ev n)

variable {D₀ : N M → Prop} {σ : Fn M}

theorem wiring_in (d : RowSet D₀) (g : Inside σ) : Inside (wiringAt D₀ σ) := by
  have u := Num.norm (V.root M)
  have w := (FnV.fixed (addresses_in g)).call u
  exact graph_exists (Num.cond (d u.lo) (w.add w) (u.add u).s)

theorem wiring_inj (h : OnRows D₀ σ) (i j : N M) (e : wiringAt D₀ σ i = wiringAt D₀ σ j) :
    i = j := by
  unfold wiringAt at e
  split at e <;> split at e
  next a b =>
    obtain ⟨u,v⟩ := cp_inj (ev_inj e)
    apply (IU882.split_all i).symm.trans
    rw [h _ _ a b u,v,IU882.split_all]
  next => exact (ev_ne_odd _ _ e).elim
  next => exact (ev_ne_odd _ _ e.symm).elim
  next => exact odd_inj e

def fill (D₀ : N M → Prop) (σ : Fn M) (x y : Real M) :=
  selectBits (wiringAt D₀ σ) (join x y)

theorem fillV (d : RowSet D₀) (g : Inside σ) {x y : Γ → Real M}
    (a : RV A x) (b : RV A y) : RV A (fun z => fill D₀ σ (x z) (y z)) :=
  selectV (wiring_in d g) (joinV a b)

theorem fill_here (d : RowSet D₀) (g : Inside σ) (h : D₀ i) (x y : Real M) :
    row M (fill D₀ σ x y) i = row M x (σ i) := by
  apply Real.by_bit
  intro k
  rw [read_bit,fill,select_bit (wiring_in d g),wiringAt,lo_cp,ite_eq_left h,addresses,
    lo_cp,hi_cp,read_bit]
  exact (join_spec x y _).1

theorem fill_else (d : RowSet D₀) (g : Inside σ) (h : ¬ D₀ i) (x y : Real M) :
    row M (fill D₀ σ x y) i = row M y i := by
  apply Real.by_bit
  intro k
  rw [read_bit,fill,select_bit (wiring_in d g),wiringAt,lo_cp,ite_eq_right h,read_bit]
  exact (join_spec x y _).2

theorem fill_joint (d : RowSet D₀) (g : Inside σ) (h : OnRows D₀ σ) (P : Real M → Prop) :
    joint (fun x y => P (fill D₀ σ x y)) ↔ Fair M P := by
  apply Iff.trans _ (select_fair (wiring_in d g) (wiring_inj h) P)
  unfold joint fill
  apply fair_congr
  intro z
  simp only [join_tapes]

end IU891.Ordered

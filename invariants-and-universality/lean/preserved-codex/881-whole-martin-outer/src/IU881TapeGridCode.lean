import IU881TapeGridOnto
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)

theorem slot_partition {i : N M} (h : i < start l m k) :
    i < l ∨ ∃ j, j < k ∧ ∃ c, c < width M m ∧ i = lineSlot (l +ₘ c) (width M m) j := by
  apply D.ind (r:=fun k => i < start l m k → i < l ∨ ∃ j, j < k ∧
    ∃ c, c < width M m ∧ i = lineSlot (l +ₘ c) (width M m) j) _ _ _ k h
  · let b := Num.norm (V.root M)
    apply D.imp ((Num.const _).lt (startV _ _ b))
    apply D.or ((Num.const _).lt (Num.const _))
    apply D.exN
    let j := Num.norm (V.last (base M))
    apply D.and (j.lt b.up)
    apply D.exN
    let c := Num.norm (V.last (base M).up)
    exact (c.lt (Num.const _)).and ((Num.const _).eq
      (((Num.const _).add c).add (numTimes (Num.const _) j.up)))
  · rw [start,lineSlot,IU862.Native.Arithmetic.mul_zero,p0]
    exact Or.inl
  intro j ih t
  rw [start_step] at t
  rcases split_sum _ _ _ t with y|⟨c,b,e⟩
  · rcases ih y with a|⟨w,p,q⟩
    · exact .inl a
    exact .inr ⟨w,trans p (next _),q⟩
  exact .inr ⟨j,next _,c,b,e.trans (Block.offset_eq _ _ _ _)⟩

theorem rows_prefix (l : N M) (m : Nat) (k : N M) (x z : Real M) :
    Cyl x (start l m k) = Cyl z (start l m k) ↔
      Cyl x l = Cyl z l ∧ rows l m k x = rows l m k z := by
  constructor
  · intro e
    have h := agreeCyl ((canonical_word (n:=start l m k) ⟨x,rfl⟩ z).mpr e)
    refine ⟨cyl_eq (fun i v => h i (tll v (leP _ _))),?_⟩
    apply grid_ext (rows_mem _ _ _ _) (rows_mem _ _ _ _)
    intro r p
    rw [rows_axis _ p,rows_axis _ p]
    exact (row_eq _ _ _ _ _).mpr (fun i t =>
      h _ (slot_before (offset_slot l (width_lt p)) (llt (zle _) (width_lt p)) t))
  rintro ⟨e,g⟩
  apply cyl_eq; intro i h
  rcases slot_partition h with q|⟨j,p,c,t,rfl⟩
  · exact agreeCyl ((canonical_word (n:=l) ⟨x,rfl⟩ z).mpr e) _ q
  obtain ⟨r,u,rfl⟩ := width_rep t
  have w := congrArg (axis r) g
  rw [rows_axis _ u,rows_axis _ u] at w
  exact (row_eq _ _ _ _ _).mp w _ p

def gridWord (l : N M) (m : Nat) (k a x : N M) :=
  pick 0 fun c => ∃ y : Real M, Cyl y l = a ∧ rows l m k y = x ∧ c = Cyl y (start l m k)

theorem gridWordV (l : N M) (m : Nat) {v : Γ → N M} (t : Num A v) (h : Num A i) (g : Num A j) :
    Num A (fun a => gridWord l m (v a) (i a) (j a)) := by
  unfold gridWord; apply Num.pick; apply D.exR
  let z := RV.view (V.last A.up)
  exact ((cylD z (Num.const _)).eq h.up.up).and (((rowsV _ _ t.up.up z).eq g.up.up).and
    ((Num.norm (V.last A)).up.eq (cylD z (startV _ _ t.up.up))))

theorem gridWord_rows (l : N M) (m : Nat) (k : N M) (x : Real M) :
    gridWord l m k (Cyl x l) (rows l m k x) = Cyl x (start l m k) := by
  apply pick_spec ⟨x,rfl,rfl,rfl⟩
  rintro _ ⟨z,e,g,rfl⟩
  exact (rows_prefix _ _ _ _ _).mpr ⟨e,g⟩

theorem gridWord_level (h : Level l a) (g : grid m k b) :
    Level (start l m k) (gridWord l m k a b) := by
  obtain ⟨x,rfl,rfl⟩ := rows_onto l h g
  exact ⟨x,gridWord_rows _ _ _ _⟩

def representative (l : N M) (m : Nat) (k a x : N M) := unword (gridWord l m k a x)
theorem rep_proj (h : Level l a) (g : grid m k b) :
    Cyl (representative l m k a b) l = a ∧ rows l m k (representative l m k a b) = b := by
  obtain ⟨x,rfl,rfl⟩ := rows_onto l h g
  rw [representative,gridWord_rows,← rows_prefix]
  exact ((canonical_word ⟨x,rfl⟩ _).mp (unword_cyl _)).symm

theorem prefix_flip_code (x : Real M) (l n : N M) :
    prefixCode l n (Cyl x l) = Cyl (orbitFlip n x) l := by
  have t := agreeCyl (unword_cyl (Cyl x l))
  apply cyl_eq
  intro i h
  rw [orbitFlip_bit,orbitFlip_bit]
  by_cases e : i = n
  · subst i; rw [t _ h]
  rw [ite_eq_right e,ite_eq_right e,t _ h]
end IU881.Freeze.Block.Fourier

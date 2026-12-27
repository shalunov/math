import Front224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {y w v i B : M.obj} {n m : N M}

def Enabled (M : Model.{u}) (I e K b y B i w : M.obj) (k : N M) :=
  let t := serial M e i
  ∃ v, Good M I K (front M I e (S t)) (splice M (front M I e (S t)) (front M I e t) w v) ∧
    degree (X M b v i) = read M y i ∧
    Evaluated (IU821FO.entry M B t) (IU222FO.row M v i) k

def Greedy (M : Model.{u}) (I e K b y B i w : M.obj) :=
  degree (X M b w i) = read M y i ∧
    ∃ k, Smallest (Enabled M I e K b y B i w) k ∧
      Evaluated (IU821FO.entry M B (serial M e i)) (IU222FO.row M w i) k

def Run (M : Model.{u}) (I e K b y B : M.obj) (n : N M) (w : M.obj) :=
  Good M I K (front M I e n) w ∧ ∀ i, M.mem i (front M I e n) → Greedy M I e K b y B i w

macro "path224" : tactic => `(tactic| repeat' first
  | with_reducible apply definable_evaluated | with_reducible apply entryD
  | with_reducible apply frontD | with_reducible apply d_diff | fc1)

theorem enabledD (I e K b y B i w : M.obj) :
    D (base M) (fun x => Enabled M I e K b y B i w (asN M x)) := by
  unfold Enabled Good X IU222FO.row serial; path224

theorem runD {z : Γ → M.obj} {t : Γ → N M} (v : Num A t) (h : V A z) :
    D A (fun x => Run M I e K b y B (t x) (z x)) := by
  unfold Run Greedy Smallest Enabled Good X IU222FO.row serial; path224

theorem enabled_eq (K b y B : M.obj)
    (u : ∀ j, M.mem j (front M I e (serial M e i)) → IU222FO.row M v j = IU222FO.row M w j) :
    Enabled M I e K b y B i v = Enabled M I e K b y B i w := by
  have l (z) : splice M (front M I e (S (serial M e i))) (front M I e (serial M e i)) v z =
      splice M (front M I e (S (serial M e i))) (front M I e (serial M e i)) w z := by
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro j hj
    rw [splice_at hj,splice_at hj]
    split
    next h => exact u j h
    rfl
  unfold Enabled
  simp only [l]

theorem consistent (p : Run M I e K b y B n v) (q : Run M I e K b y B m w)
    (a : M.mem i (front M I e n)) (c : M.mem i (front M I e m)) :
    IU222FO.row M v i = IU222FO.row M w i := by
  let R := fun t => ∃ j, M.mem j I ∧ serial M e j = t ∧ (IU222FO.row M v j).v ≠ (IU222FO.row M w j).v
  apply byContradiction
  intro bad
  have bad' := fun e => bad (Real.ext e)
  obtain ⟨hi,hn⟩ := (front_mem _).mp a
  obtain ⟨t,⟨j,hj,s,l⟩,g⟩ := least (P:=R) (by unfold R serial IU222FO.row; fo <;> exact (RV.view ((V.const _).rd (V.last _))).v) ⟨_,i,hi,rfl,bad'⟩
  have le : t ≤ serial M e i := (total _ _).resolve_right fun u => g _ u ⟨i,hi,rfl,bad'⟩
  have prev (z) (hz : M.mem z (front M I e (serial M e j))) :
      IU222FO.row M v z = IU222FO.row M w z := by
    obtain ⟨h,r⟩ := (front_mem _).mp hz
    rw [s] at r
    exact byContradiction fun e => g _ r ⟨z,h,rfl,fun x => e (Real.ext x)⟩
  rw [← s] at le
  obtain ⟨_,k,hk,ev⟩ := p.2 j ((front_mem _).mpr ⟨hj,llt le hn⟩)
  obtain ⟨_,d,hd,ew⟩ := q.2 j ((front_mem _).mpr ⟨hj,llt le ((front_mem _).mp c).2⟩)
  rw [enabled_eq K b y B prev] at hk
  rw [hk.eq hd] at ev
  exact l (congrArg Real.v (indexed_unique ev ew))

end Joined224

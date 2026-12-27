import IU863Programs

open IU16410 IU823FO Classical
open IU823FO.Machine
noncomputable section
namespace IU225.PackedProgram
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

/-- The checked Result encoding pushes the new opcode on the *right* of
the pair. The ordinary word stack in IU823WordsFO pushes on the left. -/
def back (w n : N M) := iter w (fun _ x => lo x) n

theorem back_shift (w n : N M) : back w (S n) = back (lo w) n := by
  have step : Step (M:=M) (fun _ x => lo x) := fun _ h => h.lo
  apply D.ind (r := fun k => back w (S k) = back (lo w) k) _ _ _ n
  · unfold back; fx
  · unfold back; rw [iter_succ _ step,iter_zero _ step,iter_zero _ step]
  · intro i ih; unfold back at *; rw [iter_succ _ step,iter_succ (lo w) step,ih]

/-- Decode an entry of the exact packed numerical program used by Result. -/
def opcode (w n j : N M) := hi (back w (cut (pred n) j))

theorem opcode_pack (P : M.obj) {n j : N M} (h : j < n) :
    opcode (IU863.pack M P n) n j = val M P j := by
  apply D.ind (r := fun k => j < k → opcode (IU863.pack M P k) k j = val M P j)
    _ (fun g => (lt0 _ g).elim) _ n h
  · unfold opcode back IU863.pack; fx
  intro k ih hj
  unfold opcode
  rw [IU863.pack_step,pred_s]
  rcases ltS.mp hj with rfl|e
  · rw [(cut_le _ _).mpr (IU823FO.refl _),back,
        iter_zero _ (s:=fun _ x => lo x) (fun _ h => h.lo),hi_cp]
  · rw [cutstep e,back_shift,lo_cp]
    exact ih e

/-- Register numerals and the instruction readout are computable uniformly
from their numerical coding, in any supplied internal oracle calculus. -/
theorem computes_opcode {o w n j : Fn M} (hw : Computes o w)
    (hn : Computes o n) (hj : Computes o j) :
    Computes o (fun i => opcode (w i) (n i) (j i)) :=
  (Computes.loop (s := fun _ _ v => lo v) (hn.prev.cut hj) hw
    Computes.ident.right.right.left).right

def lengthOf (c : N M) := lo c
def outputOf (c : N M) := lo (hi c)
def instruction (c j : N M) := opcode (hi (hi c)) (lengthOf c) j

theorem instruction_code {n k j : N M} (P : M.obj) (hj : j < n) :
    instruction (cp n (cp k (IU863.pack M P n))) j = val M P j := by
  unfold instruction lengthOf
  rw [hi_cp,hi_cp,lo_cp,opcode_pack P hj]

theorem computes_instruction {o c j : Fn M} (hc : Computes o c) (hj : Computes o j) :
    Computes o (fun i => instruction (c i) (j i)) :=
  computes_opcode hc.right.right hc.left hj

/-- An executable predicate uses zero for success and one for rejection. -/
def Tests (o : Fn M) (p : N M → Prop) : Prop :=
  Computes o (fun i => if p i then 0 else 1)

theorem Tests.congr {o : Fn M} {p q : N M → Prop} (h : Tests o p)
    (e : ∀ i, p i ↔ q i) : Tests o q := by
  apply h.cong; intro i; rw [e i]

theorem Tests.pull {o f : Fn M} {p : N M → Prop}
    (h : Tests o p) (hf : Computes o f) : Tests o (fun i => p (f i)) :=
  h.ap hf

theorem Tests.zero {o a : Fn M} (ha : Computes o a) :
    Tests o (fun i => a i = 0) :=
  ha.ifz (Computes.kon _) (Computes.kon _)

theorem Tests.lt {o a b : Fn M} (ha : Computes o a) (hb : Computes o b) :
    Tests o (fun i => a i < b i) :=
  ha.iflt hb (Computes.kon _) (Computes.kon _)

theorem Tests.le {o a b : Fn M} (ha : Computes o a) (hb : Computes o b) :
    Tests o (fun i => a i ≤ b i) :=
  (Tests.zero (ha.cut hb)).congr (fun _ => cut_le _ _)

theorem Tests.not {o : Fn M} {p : N M → Prop} (hp : Tests o p) :
    Tests o (fun i => ¬ p i) := by
  exact (Computes.ifz hp (Computes.kon 1) (Computes.kon 0)).cong
    (fun i => by by_cases h : p i <;> simp [h,nz])

theorem Tests.and {o : Fn M} {p q : N M → Prop} (hp : Tests o p) (hq : Tests o q) :
    Tests o (fun i => p i ∧ q i) := by
  exact (Computes.ifz hp hq (Computes.kon 1)).cong
    (fun i => by by_cases h : p i <;> simp [h,nz])

theorem Tests.or {o : Fn M} {p q : N M → Prop} (hp : Tests o p) (hq : Tests o q) :
    Tests o (fun i => p i ∨ q i) :=
  (hp.not.and hq.not).not.congr (fun i => by by_cases a : p i <;> by_cases b : q i <;> simp [a,b])

theorem Tests.imp {o : Fn M} {p q : N M → Prop} (hp : Tests o p) (hq : Tests o q) :
    Tests o (fun i => p i → q i) :=
  (hp.not.or hq).congr (fun i => by by_cases a : p i <;> by_cases b : q i <;> simp [a,b])

theorem Tests.eq {o a b : Fn M} (ha : Computes o a) (hb : Computes o b) :
    Tests o (fun i => a i = b i) :=
  ((Tests.le ha hb).and (Tests.le hb ha)).congr
    (fun _ => ⟨fun h => anti h.1 h.2,fun h => ⟨Or.inl h,Or.inl h.symm⟩⟩)

/-- Finite universal numerical check with the exact internal loop. Its
extent is a model natural, not an external finite list or standard bound. -/
theorem Tests.allBelow {o b : Fn M} {p : N M → N M → Prop}
    (hp : Tests o (fun x => p (lo x) (hi x))) (hb : Computes o b) :
    Tests o (fun i => ∀ j, j < b i → p i j) := by
  let test : Fn M := fun x => if p (lo x) (hi x) then 0 else 1
  let step : N M → N M → N M → N M :=
    fun i j acc => if test (cp i j) = 0 then acc else 1
  have calc_step : Computes o (fun x => step (lo x) (lo (hi x)) (hi (hi x))) := by
    unfold step
    exact ((hp.ap (Computes.ident.left.pair Computes.ident.right.left)).ifz
      Computes.ident.right.right (Computes.kon _))
  have comp : Computes o (fun i => iter 0 (step i) (b i)) :=
    Computes.loop hb (Computes.kon _) calc_step
  have correctness (i n : N M) :
      iter 0 (step i) n = if (∀ j, j < n → p i j) then 0 else 1 := by
    obtain ⟨t,hs⟩ := hp.1.repr
    have htf : test = val M t := hs
    have e (k : N M) : test (cp i k) = if p i k then 0 else 1 := by
      simp only [test,lo_cp,hi_cp]
    have step_def : Step (step i) := by
      intro Γ A j k hj hk
      unfold step; rw [htf]; fd
    have pD {Γ : Type u} {A : Ctx M Γ} {j : Γ → N M} (hj : Num A j) :
        D A (fun a => p i (j a)) := by
      have u : D A (fun a => test (cp i (j a)) = 0) := by rw [htf]; exact (Num.val (V.const t) ((Num.const i).cp hj)).eq (Num.const 0)
      apply u.congr
      intro a; rw [e]; by_cases v : p i (j a) <;> simp [v,nz]
    apply D.ind (r := fun n =>
      iter 0 (step i) n = if (∀ j, j < n → p i j) then 0 else 1) _ _ _ n
    · unfold step; rw [htf]
      repeat' first | with_reducible apply pD | fo4
    · rw [iter_zero _ step_def,ite_eq_left]
      exact fun j hj => (lt0 j hj).elim
    · intro k ih
      have eq : (∀ j, j < S k → p i j) ↔ (∀ j, j < k → p i j) ∧ p i k := by
        constructor
        · exact fun h => ⟨fun j hj => h j (ltS.mpr (Or.inr hj)),h k (next _)⟩
        · rintro ⟨h,l⟩ j hj
          rcases ltS.mp hj with rfl|z
          · exact l
          · exact h _ z
      rw [iter_succ _ step_def,eq]
      unfold step
      rw [e,ih]
      by_cases ht : p i k <;> simp [ht,nz]
  exact comp.cong (fun i => correctness i _)

end IU225.PackedProgram

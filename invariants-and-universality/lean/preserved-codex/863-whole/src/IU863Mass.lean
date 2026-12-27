import IU863Exchange
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def words (m : N M) := val M (level_count m).choose
def sample (m i : N M) := unword (words m i)
def volume (m : N M) := num (pow m)
def mass (m : N M) (F : Real M → Z M) := sum (pow m) (fun i => F (sample m i))
def ZR (F : Real M → Z M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃x : Γ → Real M⦄, RV A x → ZV A (fun t => F (x t))
def ZRR (F : Real M → Real M → Z M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃x y : Γ → Real M⦄, RV A x → RV A y →
    ZV A (fun t => F (x t) (y t))

theorem vol_pos (n : N M) : 0 < volume n := nltZ.mpr (pow_pos _)
theorem vol_sq (n : N M) : volume (ev n) = volume n * volume n := by
  unfold volume ev pow; rw [stretch_assoc,num_stretch]; rfl
theorem sampleD (m : N M) (u : Num A i) : RV A (fun t => sample m (i t)) :=
  unwordD (Num.val (V.const _) u)
theorem word_list (m : N M) : Lists (Level m) (pow m) (words m) := (level_count m).choose_spec

theorem sample_word (l : n < pow m) : Cyl (sample m n) m = words m n := by
  obtain ⟨r,u⟩ := (word_list _).has l
  rw [sample,u]
  exact (cyl_eq (agreeCyl (unword_cyl _))).symm

theorem sample_inj {i j : N M} (u : i < pow m) (v : j < pow m)
    (e : Agree (sample m i) (sample m j) m) : i = j :=
  (word_list _).1 _ _ u v ((sample_word u).symm.trans ((cyl_eq e).trans (sample_word v)))

theorem sample_exists (m : N M) (r : Real M) :
    ∃ i, i < pow m ∧ Agree (sample m i) r m := by
  obtain ⟨i,u,e⟩ := ((word_list m).2 _).mp ⟨r,rfl⟩
  exact ⟨i,u,agreeCyl (by rw [sample_word u,e]; exact own _ _)⟩

theorem agrees {a b : Real M} (v : Cyl a m = Cyl b m) : Agree a b m :=
  agreeCyl (by rw [v]; exact own _ _)
theorem chain {a b c : Real M} (d : Agree a b m) (e : Agree b c m) : Agree a c m :=
  fun i l => (d i l).trans (e i l)

variable {F G : Real M → Z M}
theorem ZR.array (d : ZR F) (m : N M) : ZI (fun i => F (sample m i)) :=
  fun _ _ _ u => d (sampleD _ u)
theorem ZR.add (d : ZR F) (e : ZR G) : ZR (fun x => F x + G x) :=
  fun _ _ _ u => (d u).add (e u)
theorem ZR.sub (d : ZR F) (e : ZR G) : ZR (fun x => F x - G x) :=
  fun _ _ _ u => (d u).sub (e u)
theorem ZR.mul (d : ZR F) (e : ZR G) : ZR (fun x => F x * G x) :=
  fun _ _ _ u => (d u).mul (e u)
theorem zrC (c : Z M) : ZR (fun _ => c) := fun _ _ _ _ => ZV.const _
theorem massD {F : Γ → Real M → Z M} (m : N M)
    (d : ZV A.up (fun t => F t.1 (sample m (asN M t.2)))) :
    ZV A (fun t => mass m (F t)) :=
  sumD (F:=fun t i => F t (sample m i)) (Num.const _) d

theorem massEq (m : N M) {F G : Real M → Z M} (d : ∀ x, F x = G x) :
    mass m F = mass m G := congrArg _ (funext d)
theorem massLe (m : N M) (d : ZR F) (e : ZR G) (u : ∀ x, F x ≤ G x) :
    mass m F ≤ mass m G := sumLe (d.array m) (e.array m) (fun _ _ => u _)
theorem massC (m : N M) (c : Z M) : mass m (fun _ => c) = volume m * c := sumC _ _
theorem massAdd (m : N M) (d : ZR F) (e : ZR G) :
    mass m (fun x => F x + G x) = mass m F + mass m G := sumAdd _ (d.array m) (e.array m)
theorem massMul (m : N M) (d : ZR F) (c : Z M) :
    mass m (fun x => c * F x) = c * mass m F := sumMul _ (d.array m) c
theorem massRight (m : N M) (d : ZR F) (c : Z M) :
    mass m (fun x => F x * c) = mass m F * c := by
  rw [massEq m (G:=fun x => c * F x) (fun x => by grind),massMul m d]; grind

theorem massSwap {B : Real M → Real M → Z M} (d : ZRR B) (n m : N M) :
    mass n (fun a => mass m (B a)) = mass m (fun b => mass n (fun a => B a b)) :=
  exchange (F:=fun i j => B (sample n i) (sample m j))
    (fun _ _ _ _ u v => d (sampleD _ u) (sampleD _ v)) _ _
end IU863.Labels.Walsh
end

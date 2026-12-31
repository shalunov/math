import MartinLR.Core
import FirstJump.Internal.Shifted.Minimum
import FirstJump.Minima.Internal.Jump

/-! The first one-row minimum is a definable point of the model.
All preservation conclusions concern the entire output oracle. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Minima.Internal (RandomMinimum least_closed universal swap_random)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {x y z m r A B : Real M} {F : Real M → M.obj}
set_option maxHeartbeats 1600000

theorem minimum_exists (x : Real M) : ∃ m, Minimum x m := by
  have one : (1 : N M) < pow 1 := by
    rw [pow, show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  exact least_closed (survivor one (fun n => (universal x).2.1 0 n))

theorem Minimum.unique (p : Minimum x m) (q : Minimum x r) : m = r :=
  FirstJump.Internal.Shifted.Minimum.unique (K:=fun v => ¬OpenAt (Joint.test x) 0 v) p q

theorem minimumD {Γ : Type u} {C : Ctx M Γ} {v n : Γ → Real M}
    (a : RV C v) (b : RV C n) : D C (fun t => Minimum (v t) (n t)) :=
  FirstJump.Internal.Shifted.minimumD (U:=fun t r => ¬OpenAt (Joint.test (v t)) 0 r) b
    (openD (Joint.testD a) (Num.const 0) b).neg
    (openD (Joint.testD a.up) (Num.const 0) (RV.view (V.last C))).neg

theorem Minimum.random (h : Minimum x m) : MartinLof x m :=
  ((universal x).2.2.2 m).mpr (fun t => h.1 (t 0))

theorem Minimum.mark (h : Minimum x m) : RandomMinimum x m :=
  ⟨h.random, (fun z => ¬OpenAt (Joint.test x) 0 z),
    ⟨_,(universal x).1,fun _ => Iff.rfl⟩,h⟩

theorem random_down (u : TLe x y) (v : MartinLof y z) : MartinLof x z :=
  fun p V g => v p V (Computes.trans u g)

theorem LR.of_le (u : TLe x y) : LR x y := fun _ => random_down u

theorem LR.trans (u : LR x y) (v : LR y z) : LR x z :=
  fun r h => u r (v r h)

theorem LR.lower (v : LR y z) (u : TLe x y) : LR x z := (LR.of_le u).trans v

theorem lrD {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M}
    (a : RV C s) (b : RV C t) : D C (fun q => LR (s q) (t q)) := by
  apply allR
  let z := RV.view (V.last C)
  exact (mlD b.up z).imp (mlD a.up z)

theorem Preserves.jump_random (p : Preserves F x) (e : F x = degree A)
    (l : TLe x A) (d : TLe r A) (h : MartinLof x r) : MartinLof (jump x) r := by
  obtain ⟨m,v⟩ := minimum_exists x
  have g := random_down (join_le l d) (p A e m v)
  exact random_down v.mark.jump_le (swap_random h g)

theorem Preserves.no_jump (p : Preserves F x) : ¬FirstJump.Internal.AboveJump F x := by
  rintro ⟨a,e,u⟩
  obtain ⟨m,v⟩ := minimum_exists x
  exact FirstJump.Minima.Internal.random_not_le (p a e m v) (v.mark.le_jump.trans u)

theorem common_minimum (p : FirstJump.Internal.AboveJump F x) :
    ∃ m, Minimum x m ∧ MartinLof x m ∧ TLe m (jump x) ∧
      ∀ a, F x = degree a → TLe m a := by
  obtain ⟨a,e,h⟩ := p
  obtain ⟨m,g⟩ := minimum_exists x
  exact ⟨m,g,g.random,g.mark.le_jump,fun b q =>
    g.mark.le_jump.trans (h.trans ((degree_eq _ _).mp (e.symm.trans q)).1)⟩

end MartinLR

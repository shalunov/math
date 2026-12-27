import ReadSerial

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Reach (K n m r y : V) := ∃ t, M.E t K ∧ Band h I n m r t ∧ A.CoinDraw t y

def High (K l n m r : V) (x : X) :=
  A.Prob fun y => A.Reach K n m r (h.hybrid l x y).val

def HighCode (K l n m r x : V) :=
  ∃ T, M.E T A.law ∧ ∀ y, M.E y T ↔ M.E y (h.space I D) ∧
    ∃ z, M.E z (h.space I D) ∧ Hybrid M l x y z ∧ A.Reach K n m r z

theorem high_code (K l n m r : V) (x : X) :
    A.HighCode K l n m r x.val ↔ A.High K l n m r x := by
  let p := fun y => ∃ z, M.E z (h.space I D) ∧ Hybrid M l x.val y z ∧ A.Reach K n m r z
  have eq (y : X) : p y.val ↔ A.Reach K n m r (h.hybrid l x y).val := by
    refine ⟨?_,fun e => ⟨_,(h.hybrid l x y).property,h.hybrid_spec l x y,e⟩⟩
    rintro ⟨z,hz,hy,ok⟩
    rw [← (h.hybrid_eq l x y ⟨z,hz⟩).mp hy]
    exact ok
  exact (mass_test eq).symm.trans (A.exact_mass
    (h.intro_test _ p (by unfold p Hybrid Reach Band Same CoinDraw Read Enc; zf_form) eq)).symm

theorem high_congr (x y : X) (s : M.Same l x.val y.val)
    (b : Band h I n m r t) (e : A.High K l n m r x) : A.High K l n m t y := by
  apply h.row_ae_mono e
  intro u
  have eq : h.hybrid l x (A.draws.eval u) = h.hybrid l y (A.draws.eval u) := by
    apply (h.hybrid_eq _ _ _ _).mp
    intro i v
    rw [h.hybrid_spec]
    by_cases hi : M.E i l
    · rw [s i hi v]
    simp [hi]
  change A.Reach K n m r (h.hybrid l x (A.draws.eval u)).val →
    A.Reach K n m t (h.hybrid l y (A.draws.eval u)).val
  rw [eq]
  rintro ⟨a,ha,d,ok⟩
  exact ⟨a,ha,band_trans (band_sym b) d,ok⟩

theorem frozen_same (n : V) (x y : X) : M.Same n x.val (h.hybrid n x y).val := by
  intro i hi v
  rw [h.hybrid_spec]
  simp [hi]

def Persists (K n x : V) :=
  ∀ m r, M.E m M.N → M.E r h.tape → A.Low n r x →
    A.HighCode K n n m r x → A.HighCode K (M.succ n) n m r x

theorem persist_internal (K n : V) :
    M.Internal (h.space I D) (fun x => A.Persists K n x.val) :=
  h.intro_test _ (A.Persists K n)
    (by unfold Persists Low HighCode Hybrid Reach Band Same CoinDraw Read Enc; zf_form)
    (fun _ => Iff.rfl)

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

open Ops.Model.ArrayData

theorem mix_nat (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (n : V) {p : X → Prop} (cp : z.ops.Internal _ p) :
    A.Prob p ↔ A.Prob (fun x => A.Prob fun y => p (z.model.hybrid n x y)) := by
  obtain ⟨H,e⟩ := z.model.sep I (fun i => z.ops.E i n) (by zf_form)
  rw [z.row_mix_iff d A (F:=H) (fun _ a => ((e _).mp a).1) cp]
  have eq : (fun x y : X => p (z.model.hybrid n x y)) =
      (fun x y : X => p (z.model.hybrid H x y)) :=
    funext fun x => funext fun y => congrArg p (z.model.hybrid_cut x y n e)
  exact Iff.of_eq (congrArg (fun f : X → X → Prop => A.Prob fun x => A.Prob (f x)) eq.symm)

theorem high_next (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (x : X) (e : A.High K n n m r x) :
    A.Prob fun y => A.High K (z.ops.succ n) n m r (z.model.hybrid n x y) := by
  let h := z.model
  let p := fun y => A.Reach K n m r (h.hybrid n x y).val
  have cp : z.ops.Internal _ p := by
    apply h.intro_test _ (fun y => ∃ t, z.ops.E t (h.space I D) ∧ Ops.Model.Hybrid z.ops n x.val y t ∧
      A.Reach K n m r t) (by unfold Ops.Model.Hybrid Reach Band Ops.Same CoinDraw Ops.Model.Read Ops.Enc; zf_form)
    intro y
    refine ⟨?_,fun a => ⟨_,(h.hybrid n x y).property,h.hybrid_spec n x y,a⟩⟩
    rintro ⟨t,ht,b,u⟩
    unfold p
    rw [← (h.hybrid_eq n x y ⟨t,ht⟩).mp b]
    exact u
  apply h.row_ae_mono ((z.mix_nat d A (z.ops.succ n) cp).mp e)
  intro y a
  apply h.row_ae_mono a
  intro w
  have cut (i) : z.ops.E i n ↔ z.ops.E i n ∧ z.ops.E i (z.ops.succ n) :=
    ⟨fun v => ⟨v,h.succ.mpr (.inl v)⟩,And.left⟩
  exact fun b => Eq.mp (congrArg (fun u : X => A.Reach K n m r u.val)
    (h.hybrid_meet cut x (A.draws.eval y) (A.draws.eval w)).symm) b

end ZFAD
end
end IU872.ZF


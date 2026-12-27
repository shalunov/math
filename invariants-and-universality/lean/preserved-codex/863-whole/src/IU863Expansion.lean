import IU863Orthogonal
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


variable {F G : Real M → Z M} {T U : Real M → Real M}

def coeff (m : N M) (F : Real M → Z M) (s : Real M) :=
  mass m (fun a => F a * chi m s a)
def synth (m : N M) (T : Real M → Real M) (F : Real M → Z M) (a : Real M) :=
  mass m (fun s => F s * chi m s (T a))

theorem coeffR (d : ZR F) (m : N M) : ZR (coeff m F) := by
  intro Γ A x e
  apply massD (F:=fun t a => F a * chi m (x t) a)
  have r := sampleD m (Num.norm (V.last A))
  exact (d r).mul (chiD (Num.const _) e.up r)
theorem coeffFlat (m : N M) (F : Real M → Z M) : Flat m (coeff m F) := by
  intro a b p
  exact massEq m (fun s => by rw [chi_comm m a,chi_comm m b,chi_flat m s _ _ p])
theorem synthR (p : MapR M T) (d : ZR F) (m : N M) : ZR (synth m T F) := by
  intro Γ A x e
  apply massD (F:=fun t s => F s * chi m s (T (x t)))
  have r := sampleD m (Num.norm (V.last A))
  exact (d r).mul (chiD (Num.const _) r (p e.up))

theorem expand (d : ZR F) (e : Flat m F) (a : Real M) :
    synth m id (coeff m F) a = volume m * F a := by
  let B := fun s b => F b * chi m s b * chi m s a
  have t : ZRR B := by
    intro Γ A x y u v
    exact ((d v).mul (chiD (Num.const _) u v)).mul (chiD (Num.const _) u (RV.const _))
  unfold synth coeff id
  rw [massEq m (G:=fun s => mass m (B s)) (fun s =>
    (massRight m (d.mul (chiR m s)) _).symm),massSwap t]
  have i : ZR (fun b => oneAt (Agree b a m) (F b)) :=
    fun _ _ _ u => oneD (agreeD u (RV.const _) (Num.const _)) (d u)
  rw [massEq m (G:=fun b => volume m * oneAt (Agree b a m) (F b)) (by
    intro b
    rw [massEq m (G:=fun s => F b * (chi m b (id s) * chi m a (id s))) (by
      intro s; unfold B id; rw [chi_comm _ s b,chi_comm _ s a]; grind),
      massMul m (((idWire m).zr b).mul ((idWire m).zr a)),orth_same (idWire m)]
    unfold oneAt; split <;> grind),massMul m i,massPoint d e]

theorem synth_swap (p : MapR M T) (d : ZR F) (e : ZR G) (m l : N M) :
    mass l (fun a => synth m T F a * G a) =
    mass m (fun s => F s * mass l (fun a => chi m s (T a) * G a)) := by
  let B := fun a s => F s * chi m s (T a) * G a
  have t : ZRR B := fun _ _ _ _ u v => ((d v).mul (chiD (Num.const _) v (p u))).mul (e u)
  unfold synth
  rw [massEq l (G:=fun a => mass m (B a)) (fun a =>
    (massRight m (d.mul (fun _ _ _ v => chiD (Num.const _) v (RV.const _))) _).symm),
    massSwap t]
  apply massEq; intro s
  rw [← massMul l ((show ZR (fun a => chi m s (T a)) from
    fun _ _ _ v => chiR _ _ (p v)).mul e)]
  apply massEq; intro a; unfold B; grind

theorem pairing {v w : Fn M} (p : Wires m l v T) (q : Wires m l w U) (d : ZR F) (e : ZR G) :
    mass l (fun a => synth m T F a * synth m U G a) =
    mass m (fun s => F s * mass m (fun t => G t *
      mass l (fun a => chi m t (U a) * chi m s (T a)))) := by
  rw [synth_swap p.tapeD d (synthR q.tapeD e m)]
  apply massEq; intro s
  rw [← synth_swap q.tapeD e (p.zr s)]
  congr 1
  apply massEq; intro a; grind
end IU863.Labels.Walsh
end

import IU863Peaks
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


def Family (G : N M → Real M → Z M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄ ⦃x : Γ → Real M⦄, Num A i → RV A x →
    ZV A (fun t => G (i t) (x t))
variable {G H : N M → Real M → Z M} {F : Real M → Z M}
def total (n : N M) (G : N M → Real M → Z M) (a : Real M) := sum n (fun j => G j a)
theorem Family.atReal (d : Family G) (a : Real M) : ZI (fun j => G j a) :=
  fun _ _ _ p => d p (RV.const _)
theorem Family.atNat (d : Family G) (j : N M) : ZR (G j) :=
  fun _ _ _ p => d (Num.const _) p
theorem Family.mul (d : Family G) (e : Family H) : Family (fun j a => G j a * H j a) :=
  fun _ _ _ _ p q => (d p q).mul (e p q)
theorem Family.sum (d : Family G) (n : N M) : ZR (total n G) := by
  intro Γ A x p
  exact sumD (F:=fun t j => G j (x t)) (Num.const _) (d (Num.norm (V.last A)) p.up)
theorem Family.integral (d : Family G) (m : N M) : ZI (fun j => mass m (G j)) := by
  intro Γ A x p
  exact massD (F:=fun t => G (x t)) m (d p.up (sampleD _ (Num.norm (V.last A))))
theorem Family.norm (d : Family G) (m : N M) : ZI (fun j => energy m (G j)) :=
  (d.mul d).integral m
theorem switch (d : Family G) (n m : N M) :
    mass m (total n G) = sum n (fun j => mass m (G j)) :=
  (exchange (F:=fun j i => G j (sample m i))
    (fun _ _ _ _ u v => d u (sampleD _ v)) _ _).symm

theorem total_mul (d : Family G) (e : ZR F) (n m : N M) :
    mass m (fun a => total n G a * F a) = sum n (fun j => mass m (fun a => G j a * F a)) := by
  have u : Family (fun j a => G j a * F a) := fun _ _ _ _ p q => (d p q).mul (e q)
  rw [← switch u n m]
  apply massEq; intro a
  unfold total
  rw [sumEq ((d.atReal a).mul (ziC (F a))) ((ziC (F a)).mul (d.atReal a))
    (n:=n) (by intro i _; grind),sumMul n (d.atReal a)]
  grind

theorem disjoint_energy (d : Family G)
    (g : ∀ j k, j < n → k < n → j ≠ k → mass m (fun a => G j a * G k a) = 0) :
    energy m (total n G) = sum n (fun j => energy m (G j)) := by
  have u : Family (fun j a => G j a * total n G a) :=
    fun _ _ _ _ p q => (d p q).mul (d.sum n q)
  unfold energy
  rw [total_mul d (d.sum n)]
  apply sumEq (u.integral m) (d.norm m); intro j h
  have w : Family (fun k a => G k a * G j a) :=
    fun _ _ _ _ p q => (d p q).mul (d.atNat j q)
  rw [massEq m (G:=fun a => total n G a * G j a) (by intro a; grind),
    total_mul d (d.atNat j),sumSingle (w.integral m) h (fun k y v => g k j y h v)]
  rfl

theorem schwarz64 {f : N M → Z M} (d : ZI f) :
    sum (ev (half M)) f * sum (ev (half M)) f ≤
      64 * sum (ev (half M)) (fun i => f i * f i) := by
  let s := sum (ev (half M)) f
  have a := (ziC 64).mul (d.mul d)
  have b := (ziC (-2*s)).mul d
  have c := ziC (s*s)
  have p := sumLe (n:=ev (half M)) (ziC 0) (((ziC 64).mul (a.add b)).add c) (by
    intro i _; have := square (64*f i-s); grind)
  rw [sumC,sumAdd _ ((ziC 64).mul (a.add b)) c,sumC,sumMul _ (a.add b),
    sumAdd _ a b,sumMul _ (d.mul d),sumMul _ d,nfull] at p
  unfold s at p; grind

theorem energy64 (m : N M) (d : Family G) :
    energy m (total (ev (half M)) G) ≤
      64 * sum (ev (half M)) (fun j => energy m (G j)) := by
  let n := ev (half M)
  have h := massLe m ((d.sum n).mul (d.sum n)) ((zrC 64).mul ((d.mul d).sum n))
    (fun a => schwarz64 (d.atReal a))
  rw [massMul _ ((d.mul d).sum n),switch (d.mul d)] at h
  exact h
end IU863.Labels.Walsh
end

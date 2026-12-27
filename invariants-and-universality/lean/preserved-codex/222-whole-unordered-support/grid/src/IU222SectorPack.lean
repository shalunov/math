import IU222Sectors
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}

def marked (d p m : N M) (C : Real M → Z M) (s : Real M) :=
  oneAt (Sector d p m s) (C s * C s)

def landing (d p m : N M) (C : Real M → Z M) (j : N M) (s : Real M) :=
  oneAt (Sector d p m (dual (plus d j) p m s)) (C s * C s)

def leaving (d p m : N M) (C : Real M → Z M) (j : N M) (s : Real M) :=
  marked d p m (fun t => C (dual (plus d j) p m t)) s

theorem markedR (d p m : N M) (c : ZR A₀) : ZR (marked d p m A₀) :=
  fun _ _ _ a => oneD (sectorD d p m a) ((c a).mul (c a))

theorem dual_family (d p m : N M) (c : ZR A₀) :
    Family (fun j s => A₀ (dual (plus d j) p m s)) :=
  fun _ _ _ _ j s => c (dualD ((Num.const d).add j) (Num.const p) (Num.const m) s)

theorem landingD (d p m : N M) (c : ZR A₀) : Family (landing d p m A₀) :=
  fun _ _ _ _ j s => oneD (sectorD d p m (dualD ((Num.const d).add j) (Num.const p)
    (Num.const m) s)) ((c s).mul (c s))

theorem leavingD (d p m : N M) (c : ZR A₀) : Family (leaving d p m A₀) :=
  fun _ _ _ _ j s => oneD (sectorD d p m s)
    (((dual_family d p m c) j s).mul ((dual_family d p m c) j s))

theorem landing_local (d p j : N M) (v : Flat m A₀) : Flat m (landing d p m A₀ j) := by
  intro r s e
  have u := dual_agree (plus d j) p e
  have z := sector_local d p (m:=m)
  unfold landing
  rw [v _ _ e,show Sector d p m (dual (plus d j) p m r) =
    Sector d p m (dual (plus d j) p m s) from propext ⟨z _ _ u,z _ _ (fun i l => (u i l).symm)⟩]

theorem pack_point (d p m : N M) (c : ZR A₀) (s : Real M) :
    IU863.Labels.Walsh.total (eight M) (landing d p m A₀) s ≤ A₀ s * A₀ s := by
  have v := (landingD d p m c).atReal s
  by_cases a : ∃ i, i < eight M ∧ Sector d p m (dual (plus d i) p m s)
  · obtain ⟨i,l,e⟩ := a
    rw [IU863.Labels.Walsh.total,sumSingle v l (fun j t q => one_no (fun g => q (exclusive t l g e)) _),
      landing,one_yes e]
    grind
  unfold IU863.Labels.Walsh.total
  rw [sumEq v (ziC 0) (n:=eight M) (fun i t => one_no (fun g => a ⟨i,t,g⟩) _),sumC]
  have := IU863.Labels.Walsh.square (A₀ s)
  grind

theorem pack (d p : N M) (c : ZR A₀) (v : Flat m A₀) :
    sum (eight M) (fun j => mass m (leaving d p m A₀ j)) ≤ energy m A₀ := by
  have q := landingD d p m c
  have r (j) : mass m (leaving d p m A₀ j) = mass m (landing d p m A₀ j) := by
    let H := dual (plus d j) p m
    have y : MapR M H := fun _ _ _ a => dualD (Num.const _) (Num.const _) (Num.const _) a
    rw [← massPerm y (dual_invol _ _ _) (fun _ _ a => dual_agree _ _ a)
      (q.atNat j) (landing_local d p j v)]
    exact massEq _ fun s => by simp only [leaving,marked,landing,H,dual_invol]
  rw [sumEq ((leavingD d p m c).integral m) (q.integral m) (fun j _ => r j),← switch q]
  exact massLe m (q.sum _) (c.mul c) (pack_point d p m c)

end Switch
end IU222FO.Decode

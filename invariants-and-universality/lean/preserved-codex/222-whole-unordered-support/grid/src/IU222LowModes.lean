import IU222SectorBound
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


def low (C : Real M → Z M) (j : N M) (s : Real M) :=
  oneAt (bit s j = 1) (2 * C s)

theorem lowD (c : ZR A₀) : Family (low A₀) :=
  fun _ _ _ _ j s => oneD ((bitD s j).eq (Num.const _)) ((ZV.const _).mul (c s))

theorem low_point (c : ZR A₀) (l : i < b) (v : bit s i = 1) :
    A₀ s * A₀ s ≤ sum b (fun j => low A₀ j s * low A₀ j s) := by
  have x := (lowD c).atReal s
  have u : ZI (fun j => oneAt (j = i) (A₀ s * A₀ s)) :=
    fun _ _ _ j => oneD (j.eq (Num.const _)) (ZV.const _)
  have y := sumLe (n:=b) u (x.mul x) (by
    intro j _
    by_cases e : j = i
    · subst j
      rw [one_yes rfl,low,one_yes v]
      have := IU863.Labels.Walsh.square (A₀ s)
      grind
    rw [one_no e]
    exact IU863.Labels.Walsh.square _)
  rwa [sumPoint,one_yes l] at y

theorem md_pos (C : Real M → Z M) (d p m : N M) (s : Real M) :
    0 ≤ marked d p m C s := by
  unfold marked
  by_cases a : Sector d p m s
  · rw [one_yes a]; exact IU863.Labels.Walsh.square _
  rw [one_no a]; grind

theorem coverage (d m : N M) (c : ZR A₀)
    (z : ∀ s, IU863.Labels.Walsh.Empty m s → A₀ s = 0) (s : Real M) :
    A₀ s * A₀ s ≤ marked d 0 m A₀ s + marked d 1 m A₀ s +
      sum (baseDelay d) (fun j => low A₀ j s * low A₀ j s) := by
  have x := (lowD c).atReal s
  have h := sumLe (n:=baseDelay d) (ziC 0) (x.mul x) (fun _ _ => IU863.Labels.Walsh.square _)
  rw [sumC] at h
  have g := md_pos A₀ d 0 m s
  have u := md_pos A₀ d 1 m s
  by_cases t : IU863.Labels.Walsh.Empty m s
  · rw [z s t]; grind
  obtain ⟨i,l,e⟩ := leading t
  rcases split_lt i (baseDelay d) with k|k
  · have := low_point c k e.1
    grind
  rcases tint_cases i with p|p
  · have j : marked d 0 m A₀ s = A₀ s * A₀ s := one_yes ⟨i,l,e,k,p⟩ _
    grind
  have j : marked d 1 m A₀ s = A₀ s * A₀ s := one_yes ⟨i,l,e,k,p⟩ _
  grind

theorem dual_bound (d : N M) (c : ZR A₀) (v : Flat m A₀)
    (z : ∀ s, IU863.Labels.Walsh.Empty m s → A₀ s = 0) :
    2 * energy m A₀ ≤ budget d 0 m A₀ + budget d 1 m A₀ +
      4 * sum (baseDelay d) (fun j => energy m (low A₀ j)) := by
  have a := sector_bound d 0 c v
  have b := sector_bound d 1 c v
  have t := markedR d 0 m c
  have u := markedR d 1 m c
  have g := (lowD c).mul (lowD c)
  have r := massLe m (c.mul c) ((t.add u).add (g.sum _)) (coverage d m c z)
  rw [massAdd _ (t.add u) (g.sum _),massAdd _ t u,switch g] at r
  unfold energy at *
  grind

end Switch
end IU222FO.Decode

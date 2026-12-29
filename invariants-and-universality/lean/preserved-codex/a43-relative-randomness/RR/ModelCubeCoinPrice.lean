import RR.ModelCubeBernoulli
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open OpenMass
variable {U B : Real M}

theorem rank_price (s : Scheme U a g i₀) (b : Brackets g) (h : Hit U a n w) (p : N M) :
    stretch (S (number n w)) p ≤ stretch (hi (g (cp i₀ p))) n := by
  obtain ⟨r,rfl,x,y,m,u⟩ := h
  have c := b.coherent i₀ (lo x) p
  have e := rank_agree ((sample_mem x).same u)
  have z := (s x).mp m
  unfold number at z
  rw [e] at z
  obtain ⟨v,t⟩ := apart y
  rw [number_cyl,t,stretch_assoc (hi _)]
  apply ll (stretch_mono p (Sle.mpr (rank_grow r z v)))
  rw [stretch_swap]
  exact stretch_mono _ c

theorem coin_ceiling (s : Scheme U a g i₀) (b : Brackets g) (p : N M) :
    AtMost U a p (hi (g (cp i₀ p))) := by
  intro n
  let y := stretch (hi (g (cp i₀ p))) n
  refine ll (stretch_mono _ ?_) (down_spec p y).1
  apply (hit_count _ _ _).le (segment_card _) (number_in _)
    _ (fun _ _ u v => number_inj _ _ (hit_level u) (hit_level v))
  intro i h
  have l := rank_price s b h p
  have r : S (number n i) ≤ down p y :=
    (total _ _).resolve_right (fun t => nlt (ll (stretch_mono p (Sle.mpr t)) l)
      (down_spec p y).2)
  exact Sle.mp r

theorem edge_ceiling (B : Real M) (a p : N M) : AtMost B a p (S (Chart.edge B a p)) :=
  fun n => (total _ _).resolve_right (fun t => (edge_spec B a p).2 ⟨n,.inr t⟩)

theorem coin_transfer (s : Scheme U a g i₀) (b : Brackets g) (c : Cube g)
    (m : ∀ X, OpenAt U a X ↔ OpenAt B r X) (p q : N M) :
    stretch (lo (g (cp i₀ p))) q ≤ stretch (S (Chart.edge B r q)) p ∧
    stretch (Chart.edge B r p) q ≤ stretch (hi (g (cp i₀ q))) p := by
  constructor
  · have h := OpenMass.mono (fun X => (m X).mp) (edge_ceiling B r q)
    exact ll (stretch_mono q (charge_lower s c p)) (h p)
  have h := OpenMass.mono (fun X => (m X).mpr) (coin_ceiling s b q)
  obtain ⟨n,z⟩ := (edge_spec B r p).1
  apply cancel_stretch (n:=n)
  rw [stretch_swap,stretch_swap (hi _)]
  apply ll (stretch_mono _ z)
  rw [stretch_swap]
  exact stretch_mono _ (h n)

end RR.Internal.Cubical

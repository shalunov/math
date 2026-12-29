import RR.ModelGridClock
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

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

open Chart OpenMass
variable {B b U W R D E H : Real M} {q p : Op M} {k : N M} {u l : Fn M}
variable {g : Real M → Real M} {V : N M → Real M}

theorem quick_tail
    (v : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r)
    (w : Inside u) (a : Small H) (y : ∀ x, ¬AllOpen H x → Single (focus p) R x)
    {t : Real M} (j : Saving u l precision V R t p) :
    ∃ n, S (S k) ≤ n ∧ ∀ t, n ≤ t → ∃ H, ∀ h, H ≤ h → BrokenGrid B (trim q t) u l V (S (S k)) n h := by
  let L := S (S k)
  obtain ⟨T,o,b⟩ := quick_code B R q (focus p) L
  have f : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (name B q x) :=
    fun x w => (name_reads (v _ w)).1
  have p₀ : ∃ n, pow n < stretch (charge T (ev L) n) (S k) := by
    apply Classical.byContradiction
    intro r
    exact bad (from_finite_counts (a:=name B q)
      (fun x i => (name_reads (v x (e x i))).2.2) z s (fun x i => f x (e x i))
      (outside_small a y _) (o (ev L)) (fun n => (total _ _).resolve_right (fun b => r ⟨n,b⟩)))
  obtain ⟨n,m⟩ := p₀
  have B₀ := budget_everywhere d f
  have c := consistency a y
  have b₁ := trim_budget B₀ n
  have l₀ := (grid_obstruction b₁ c (fun x i => ⟨(b _ _ x i).1,(b _ _ x i).2 n (refl _)⟩) m).1
  refine ⟨n,l₀,fun r i => ?_⟩
  exact broken_tail w a y j (persist_clean (trim_budget B₀ r) c l₀ (fun x u => (b _ _ x u).2 _ i) m)

end RR.Internal.Cubical

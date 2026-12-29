import RR.ModelGridCheap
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
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

theorem common_grid (v : FixedPoint (lawMap baseTape o) g) (p : Program o)
    (b : Brackets f) (n : N M) :
    ∃ r, ∀ x y z, r ≤ y → y ≤ x → y ≤ z →
      ∀ α β, Inside α → Inside β → Lists (Level x) (pow x) α →
        Lists (Outside x y) (pow (plus x y)) β →
        ∀ τ m j U V, τ ≤ m → m < n → Priced (record f) (record g) U m V →
          ¬Gap (table (record g) α β τ y z m) f V (plus x y) z m j (programLength m) := by
  obtain ⟨r,c⟩ := uniform_cheap v b n
  refine ⟨r,fun x y z a s t α β u w q h τ m j U V m₀ l k e => ?_⟩
  obtain ⟨i,d,z₀,p₀,r₀,_,d₀,f₀,e₀⟩ := e
  have y₀ := program_hit p s t u w q h r₀
  have g₀ := guard_necessary k f₀ d₀ _ (mesh_listed m₀ p₀)
  obtain ⟨y',b₀,l₀,c₀⟩ := c τ m i m₀ l p₀ y₀ j g₀
  have a₀ := ll b₀ a
  obtain ⟨w,e,d⟩ := fire_answer p b.inside u w q h (ll a₀ s) a₀ (ll a₀ t) l₀ c₀
  have sub : ∀ i z', table (record g) α β τ y z m i z' → Level z z' := fun _ _ a => a.1
  have y := singleton_high (f:=f) (n:=j) sub e (fun s t => (e₀ s t).1)
  rw [stamp_scale,stamp_cost _ _ _ _ _ (fun i z' r => sub _ _ (e.2.1 i z' r))] at y
  exact ir _ (trans y d)

end RR.Internal.Cubical

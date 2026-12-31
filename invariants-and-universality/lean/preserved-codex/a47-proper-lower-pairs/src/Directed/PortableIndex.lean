import Directed.Opcode
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

/-- Programs on raw tapes, with no distinguished left column. -/
def AllOracles (f : Fn M) := ∃ e, ∀ X, Implements X e f

theorem allOraclesD {G : Γ → Fn M} (u : FnV A G) : D A (fun z => AllOracles (G z)) := by
  apply D.exN; apply D.allR; apply D.allN; apply D.allN
  let e := (Num.norm (V.last A)).up.up.up
  let z := (RV.view (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  exact (Program.evalD z e i j).iff ((u.up.up.up.up.call i).eq j)

theorem machineSet (M : Model.{u}) : ∃ W, ∀ f : Fn M, IU823FO.Table W f ↔ Inside f ∧ AllOracles f := by
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => AllOracles (val M z)) (allOraclesD (FnV.rd (V.root _)))
  refine ⟨W,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,g⟩
    exact ⟨⟨z,g⟩,g.fun_eq ▸ ((u z).mp m).2⟩
  rintro ⟨⟨z,g⟩,p⟩
  exact ⟨z,(u z).mpr ⟨graph_bound g,by rwa [g.fun_eq]⟩,g⟩

theorem null_compile (h : Computes (Null M) f) : AllOracles f := by
  obtain ⟨W,w⟩ := machineSet M
  have c : Closed (Null M) W := by
    intro t u m
    apply (w t).mpr
    refine ⟨u,?_⟩
    rcases m with rfl|rfl|⟨v,rfl⟩|⟨f,fW,r⟩|⟨f,g,fW,gW,r⟩|⟨f,g,l,fW,gW,lW,rfl⟩
    · exact ⟨Finite.const 0,fun z => exact_base (fun t i j => by
        rw [rule_const];exact Iff.of_eq (congrArg (fun k => j = k) (zero_bit M i).symm))⟩
    · exact ⟨arg M,fun z => exact_base (rule_arg _)⟩
    · exact ⟨Finite.const v,fun z => exact_base (fun t => rule_const _ t v)⟩
    · obtain ⟨e,d⟩ := ((w _).mp fW).2
      rcases r with rfl|rfl|rfl|r
      · exact ⟨incr e,fun z => exact_unary (d z) S (fun t => rule_incr _ t e)⟩
      · exact ⟨projL e,fun z => exact_unary (d z) lo (fun t => rule_projL _ t e)⟩
      · exact ⟨projR e,fun z => exact_unary (d z) hi (fun t => rule_projR _ t e)⟩
      exact ⟨Finite.search e,fun z => exact_search (d z) r⟩
    · obtain ⟨_,s,d⟩ := (w _).mp fW
      obtain ⟨v,t,e⟩ := (w _).mp gW
      rcases r with rfl|rfl|rfl
      · exact ⟨Finite.comp s t,fun z => fixed_comp (d z) (e z)⟩
      · exact ⟨Finite.pair s t,fun z => exact_pair (d z) (e z)⟩
      exact ⟨prec s t,fun z => exact_rec (d z) (e z) u v⟩
    obtain ⟨_,s,d⟩ := (w _).mp fW
    obtain ⟨_,t,e⟩ := (w _).mp gW
    obtain ⟨_,v,b⟩ := (w _).mp lW
    exact ⟨Finite.branch s t v,fun z => exact_branch (d z) (e z) (b z)⟩
  exact ((w _).mp (h.2 W c)).2

end Product

end Directed

import MBV.CapEmbed
import MBV.Walks
import MBV.Levels
import MBV.SheetSize
import MBV.AllOrdinary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

/-- On the checked roster the host already has short ground supports
for its stars. The guest neighbor lists can be arbitrary names. -/
theorem capped_universal (hp : Nonempty P) (hr : r.IsSingular)
    (hb : ∀ k < r, Bank P k (succ (succ (max ℵ₀ k)))) (l : Levels r) :
    ∃ H : BooleanSimpleGraph B V, (∀ x, #{y | H.bit x y ≠ ⊥} < r) ∧ Capped l H ∧
      ∀ G : BooleanSimpleGraph B V, Capped l G → ∃ f, MapAt ⊤ G H f := by
  obtain ⟨m,hm⟩ := rank_walks (P := P) hr l
  obtain ⟨t⟩ := sheets_exist hp hr hb m
  obtain ⟨e⟩ := Cardinal.eq.1 (show #V = #(Portals t) from (mk_ord_toType _).trans t.size.symm)
  let H := t.host.relabel e
  have small (x : V) : #{y | H.bit x y ≠ ⊥} < r := by
    let f (y : {y | H.bit x y ≠ ⊥}) : {b | t.host.bit (e x) b ≠ ⊥} := ⟨e y.val,y.property⟩
    have fi : Function.Injective f := fun _ _ h =>
      Subtype.ext (e.injective (congrArg (fun b : {b | t.host.bit (e x) b ≠ ⊥} => b.val) h))
    exact (mk_le_of_injective fi).trans_lt (t.small_star _)
  exact ⟨H,small,capped_of_small l small,fun G h => t.embeds e G (hm G h)⟩

#print axioms capped_universal
end MixedBV

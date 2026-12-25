import BNumerical
import BEq
import BHRegular
import BTLocalCover
import BTBorelBank

/-! Standard Borel internal hosts over a countable field. The hypotheses
only cover the guest as an abstract algebra and impose no measurable
structure on guests, embeddings, projections or generating families. -/
namespace Blocks
open InvariantsUniversality.KunenBorel Cardinal

variable {k : Type} [Field k] [Countable k] {lie : Bool}
  {T : Set (Term k × Term k)} {n : ℕ}

theorem kunen_upper (he : Exact lie T n) (hK : Kunen ℝ) : BorelHost lie T n true := by
  let _ : MeasurableSpace k := ⊤
  let _ : MeasurableSingletonClass k := ⟨fun _ => trivial⟩
  obtain ⟨R,hR,recv⟩ := borel_sheet_bank (lie := lie) (T := T) (n := n) hK
  let P := fun i : Sheet.readers lie T n R => i.val
  have hp : ∀ i, (P i).Good lie T n := fun i => i.property.1
  obtain ⟨A⟩ := System.exists_system (P := P) hp
  have hc : Coherent P n := Sheet.readers_comparable lie T n R
  obtain ⟨Φ,hΦ⟩ := A.assemble he hc
  have guard : System.Guard P := local_cover he hR
  have hv := System.visible_of_readers hR A hΦ guard
  let φ := (LinearMap.fst k (ℕ → k) (ℕ → k)).comp Φ
  obtain ⟨d,reg⟩ := A.regular_quotient φ (A.eq_measurable he hΦ hv guard)
    (fun x => (A.value_measurable he hv x).fst)
  let _ := d
  obtain ⟨H,s,hH,hM,p,hom,ker⟩ := borel_pushout A.K A.ann φ he A.model A.g A.gen A.del
    mk_nat.le A.top A.invariant reg
  refine ⟨H,s,hH,hM.1.1,fun _ => hM,?_⟩
  intro G hG hm
  obtain ⟨i,e⟩ := recv G hG hm
  exact e.trans (A.simultaneous Φ hΦ p hom ker i)

theorem exact_Borel (hn : 1 ≤ n) (he : Exact lie T n) :
    (Kunen ℝ ↔ BorelHost lie T n true) ∧ (Kunen ℝ ↔ BorelHost lie T n false) :=
  ⟨⟨kunen_upper he,fun h => Borel_kunen hn he (Borel_external h)⟩,
   ⟨fun h => Borel_external (kunen_upper he h),Borel_kunen hn he⟩⟩

end Blocks

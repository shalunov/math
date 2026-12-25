import BSimultaneous
import BTBank
import BLower

namespace Blocks
universe u
open Cardinal IU.Root.Packing
variable {k : Type u} [Field k] {lie : Bool} {T : Set (Term k × Term k)}
    {n : ℕ} {μ δ a b q : Cardinal.{u}}

theorem Embeds.trans {G H J : Algebra k} (h : Embeds G H) (j : Embeds H J) : Embeds G J := by
  obtain ⟨f,fi,fm⟩ := h
  obtain ⟨g,gi,gm⟩ := j
  exact ⟨g.comp f,gi.comp fi,fun x y => by simp only [LinearMap.comp_apply,fm,gm]⟩

theorem upper (he : Exact lie T n) (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a) (ha : a ≤ 2^δ)
    (hb : a ≤ b) (hp : b^δ = b) (hk : #k ≤ a) (internal : Bool) :
    Budget lie T n μ a b (ArrayNumber (n+1) a b Bitslot.{u}) internal := by
  obtain ⟨J,S,hJ,hS,cover⟩ := sheet_bank (lie := lie) (T := T) (n := n) hμ hm hd ha hb hp hk
  have hmb := (hm.trans hd).trans hb
  have hi := hμ.trans hmb
  have hsize : #(Slot b × Slot μ) ≤ b :=
    slot_card_pair hi (mk_ord_toType _).le ((mk_ord_toType _).trans_le hmb)
  choose H hh hh' recv using fun j =>
    System.build (P := fun i : S j => i.val) he (hS j).2 (hS j).1
      (mk_ord_toType μ).le hi (hk.trans hb) hsize
  refine ⟨J,H,hJ,fun j => ⟨hh j,(hh' j).1.1,fun _ => hh' j⟩,?_⟩
  intro G hg hm'
  obtain ⟨j,i,e⟩ := cover G hg hm'
  exact ⟨j,e.trans (recv j i)⟩

theorem exact_numerical (hn : 1 ≤ n) (he : Exact lie T n) (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ)
    (hd : δ ≤ a) (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b) (hk : #k ≤ a) (internal : Bool) :
    Budget lie T n μ a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u} ≤ q := by
  have _hc : 2 ≤ n+1 := Nat.succ_le_succ hn
  refine ⟨arbitrary_lower he hμ ((hμ.trans hm).trans hd) hk hb,fun hq => ?_⟩
  obtain ⟨J,H,hJ,hsize,hcover⟩ := upper he hμ hm hd ha hb hp hk internal
  exact ⟨J,H,hJ.trans hq,hsize,hcover⟩

theorem least_number (hn : 1 ≤ n) (he : Exact lie T n) (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ)
    (hd : δ ≤ a) (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b) (hk : #k ≤ a) (internal : Bool) :
    sInf {q | Budget lie T n μ a b q internal} = ArrayNumber (n+1) a b Bitslot.{u} := by
  have h : {q | Budget lie T n μ a b q internal} = Set.Ici (ArrayNumber (n+1) a b Bitslot.{u}) :=
    Set.ext (fun _ => exact_numerical hn he hμ hm hd ha hb hp hk internal)
  rw [h,csInf_Ici]

end Blocks

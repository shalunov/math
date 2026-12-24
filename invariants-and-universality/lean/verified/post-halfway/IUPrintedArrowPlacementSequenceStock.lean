import IUPrintedArrowBalancedHeadStock
import IUPrintedDegreeCNFCapacityStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 6600000
variable {a : Ordinal.{u}}

def arrowRankInclusion {a b : Ordinal.{u}} (h : a≤b) : Rank a ↪o Rank b :=
  OrderEmbedding.ofStrictMono (fun x : Rank a=>⟨x.1,(show x.1<a from x.2).trans_le h⟩)
    (fun _ _ h=>h)

def arrowRankCast {a b : Ordinal.{u}} (h : a=b) : Rank a ≃o Rank b :=
  by subst b; exact OrderIso.refl _

theorem arrowRankCast_val {a b : Ordinal.{u}} (h : a=b) (x : Rank a) :
    (arrowRankCast h x).1=x.1 := by subst b; rfl

def ArrowPlacement (p : ℕ) (A : DegreeCNF a) (f : Rank a→Fin p) : Prop :=
  ∃ s,∃ g : Rank (arrowHeight p a) ↪o Rank a, ∀ r,
    f (g r)=s ∧ ((g r).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u}) ∨ r.1=0 ∨
      (arrowExceptional p A ∧ r.1=arrowGamma p A ∧ (g r).1=sums A.exponents))

theorem arrowPlacement_from_short_head (p : ℕ) (A : DegreeCNF a) (f : Rank a→Fin p)
    (s : Fin p) (d : Ordinal.{u}) (g : Rank d ↪o Rank (sums A.exponents))
    (hg : ∀ r,f (arrowRankInclusion (le_self_add.trans_eq A.height) (g r))=s ∧ SuccessorPosition (g r))
    (hD : arrowHeight p a≤d) : ArrowPlacement p A f := by
  let i : Rank (sums A.exponents) ↪o Rank a := arrowRankInclusion (le_self_add.trans_eq A.height)
  let k := (arrowRankInclusion hD).trans (g.trans i)
  refine ⟨s,k,fun r=>?_⟩
  obtain ⟨hh,ho⟩ := hg (arrowRankInclusion hD r)
  exact ⟨hh,Or.inl (by
    obtain ⟨z,hz⟩ := ho
    exact ⟨z,hz.symm⟩)⟩

theorem arrowPlacement_for_any_coloring (p : ℕ) (hp : 2≤p)
    (A : DegreeCNF a) (f : Rank a→Fin p) : ArrowPlacement p A f := by
  let l := sums A.exponents
  let γ := arrowGamma p A
  have i : l≤a := le_self_add.trans_eq A.height
  let fL : Rank l→Fin p := f ∘ arrowRankInclusion i
  have hp0 : 0<p := by omega
  by_cases hDiv : arrowHeadDivisible p A
  · have hH : arrowHeight p a=γ+(arrowNatCeil A.tail p : Ordinal.{u}) :=
      (arrowHeight_divisible_head p A hDiv).2
    obtain ⟨L,hLE,hL⟩ := arrow_allocate_successor_blocks A.exponents A.positive fL
    have hAll (s : Fin p) := arrowBlocks_pairwise L (hLE.symm ▸ A.descending) s
    by_cases hLarge : ∃ s,γ<sums (arrowBlocks L s)
    · obtain ⟨s,hs⟩ := hLarge
      obtain ⟨g,hg⟩ := hL s
      have hPositive : ∀ d∈L.map Prod.fst,0<d := hLE.symm ▸ A.positive
      have hBound : arrowHeight p a≤sums (arrowBlocks L s) := by
        rw [hH]
        exact (arrow_posLists_finite_tail_lt (arrowDividedHeadList_pairwise p A) (hAll s)
          (arrowDividedHeadList_positive p A) (arrowPosBlocks L hPositive s) hs _).le
      exact arrowPlacement_from_short_head p A f s _ g hg hBound
    · have hBal := arrowBalanced_of_no_larger p A L hLE hDiv
        (fun s=>not_lt.mp (fun h=>hLarge ⟨s,h⟩))
      by_cases hZero : A.tail=0
      · let s : Fin p := ⟨0,hp0⟩
        obtain ⟨g,hg⟩ := hL s
        have hBound : arrowHeight p a≤sums (arrowBlocks L s) := by
          rw [hH,hZero,hBal s]
          simp [arrowNatCeil,γ]
        exact arrowPlacement_from_short_head p A f s _ g hg hBound
      · let keep := decide (l=0 ∨ A.tail%p=1)
        let fT (j : Fin A.tail) := f (A.rawTail j)
        have keepGuard (hk : keep=false) : A.tail%p≠1 := by
          intro hn
          have he := of_decide_eq_false hk
          exact he (Or.inr hn)
        obtain ⟨s,k,hk,hKeep⟩ := arrow_tail_slots (Nat.pos_of_ne_zero hZero) hp keep keepGuard fT
        obtain ⟨g,hg⟩ := hL s
        let head : Rank γ ↪o Rank l := (arrowRankCast (hBal s).symm).toOrderEmbedding.trans g
        let tail : Rank (arrowNatCeil A.tail p : Ordinal.{u}) ↪o Rank (A.tail : Ordinal.{u}) := ((printedFiniteRankOrderIso (arrowNatCeil A.tail p)).symm.toOrderEmbedding.trans k).trans
          (printedFiniteRankOrderIso A.tail).toOrderEmbedding
        let app := OrderEmbedding.ofStrictMono (rankAppendFun head tail)
          (rankAppendFun_strict head tail head.strictMono tail.strictMono)
        let place := ((arrowRankCast hH).toOrderEmbedding.trans app).trans
          (arrowRankCast A.height).toOrderEmbedding
        refine ⟨s,place,fun r=>?_⟩
        let z := arrowRankCast hH r
        have hz : z.1=r.1 := arrowRankCast_val hH r
        change f (arrowRankCast A.height (rankAppendFun head tail z))=s ∧
          ((arrowRankCast A.height (rankAppendFun head tail z)).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u})
            ∨ r.1=0 ∨ (arrowExceptional p A ∧ r.1=γ ∧
              (arrowRankCast A.height (rankAppendFun head tail z)).1=l))
        by_cases hzL : z.1<arrowGamma p A
        · let x : Rank (sums (arrowBlocks L s)) := arrowRankCast (hBal s).symm ⟨z.1,hzL⟩
          have hApp : rankAppendFun head tail z=rankAppendLeft l _ (g x) := by
            unfold rankAppendFun
            split
            · rfl
            · exact False.elim (‹¬z.1<γ› hzL)
          rw [hApp]
          have hEq : arrowRankCast A.height (rankAppendLeft l (A.tail : Ordinal.{u}) (g x))=
              arrowRankInclusion i (g x) := Subtype.ext (arrowRankCast_val A.height _)
          change f (arrowRankCast A.height (rankAppendLeft l _ (g x)))=s ∧ _
          rw [hEq]
          obtain ⟨hCol,k',hS⟩ := hg x
          exact ⟨hCol,Or.inl ⟨k',hS.symm⟩⟩
        · let x := rankAppendCutoff _ _ z (le_of_not_gt hzL)
          have hApp : rankAppendFun head tail z=rankAppendRight l _ (tail x) := by
            unfold rankAppendFun
            split
            · exact False.elim (hzL ‹z.1<γ›)
            · rfl
          rw [hApp]
          let j := (printedFiniteRankOrderIso (arrowNatCeil A.tail p)).symm x
          have jVal : (j.1 : Ordinal.{u})=x.1 := by
            rw [← printedRankNumber_cast (arrowNatCeil A.tail p) x]
            rfl
          let t := k j
          have tVal : (tail x).1=(t.1 : Ordinal.{u}) := by
            change ((printedFiniteRankOrderIso A.tail) t).1=(t.1 : Ordinal.{u})
            rw [←printedRankNumber_cast A.tail ((printedFiniteRankOrderIso A.tail) t)]
            change (((printedFiniteRankOrderIso A.tail).symm ((printedFiniteRankOrderIso A.tail) t)).1 :
              Ordinal.{u})=(t.1 : Ordinal.{u})
            rw [OrderIso.symm_apply_apply]
          have hx : arrowRankCast A.height (rankAppendRight l _ (tail x))=A.rawTail t := by
            apply Subtype.ext
            rw [arrowRankCast_val]
            change l+(tail x).1=l+(t.1 : Ordinal.{u})
            rw [tVal]
          change f (arrowRankCast A.height (rankAppendRight l _ (tail x)))=s ∧ _
          rw [hx]
          refine ⟨hk j,?_⟩
          by_cases ht : t.1=0
          · have hj : j.1=0 := by
              have hh := fin_index_le_image k j
              change j.1≤t.1 at hh
              omega
            have hZ : r.1=γ := by
              have hX := rankAppendCutoff_read (r:=z) (le_of_not_gt hzL)
              have he := congrArg Subtype.val hX
              change γ+x.1=z.1 at he
              rw [←jVal,hj,Nat.cast_zero,add_zero,hz] at he
              exact he.symm
            by_cases hL0 : l=0
            · exact Or.inr (Or.inl (hZ.trans (arrowGamma_zero_of_head_zero hp0 A hDiv hL0)))
            · have hK : keep=true := by
                cases h : keep with
                | true=>rfl
                | false=>exact False.elim (lt_irrefl _ (ht ▸ hKeep h j))
              have ho : l=0 ∨ A.tail%p=1 := of_decide_eq_true hK
              refine Or.inr (Or.inr ⟨⟨hDiv,bot_lt_iff_ne_bot.mpr hL0,ho.resolve_left hL0⟩,hZ,?_⟩)
              change l+(t.1 : Ordinal.{u})=l
              simp [ht]
          · obtain ⟨k',hT⟩ := Nat.exists_eq_succ_of_ne_zero ht
            refine Or.inl ⟨l+(k' : Ordinal.{u}),?_⟩
            change Order.succ (l+(k' : Ordinal.{u}))=l+(t.1 : Ordinal.{u})
            rw [hT,Nat.succ_eq_add_one,Nat.cast_add_one,Order.succ_eq_add_one,add_assoc]
  · have hE : ∃ d,0<d ∧ ¬p∣A.exponents.count d := by
      by_contra! hn
      exact hDiv hn
    obtain ⟨s,g,hg⟩ := arrowPalette_dominates p hp0 A.exponents A.descending A.positive fL
    exact arrowPlacement_from_short_head p A f s _ g hg (arrowHeight_nondisible_head p A hE).le

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowPlacement_for_any_coloring

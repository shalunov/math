import IUPrintedArrowSuccessorBlocksStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
variable {C : Type v} [DecidableEq C]

@[reducible] def arrowStackHeight : List (Ordinal.{u}×C)→Ordinal.{u}
  | []=>0
  | (e,_)::P=>(ω : Ordinal.{u})^e+arrowStackHeight P

omit [DecidableEq C] in
theorem arrowStackHeight_eq (P : List (Ordinal.{u}×C)) : arrowStackHeight P=sums (P.map Prod.fst) := by
  induction P with
  | nil=>rfl
  | cons hd P ih=>rcases hd with ⟨e,s⟩; rw [arrowStackHeight,List.map_cons,sums_cons,ih]

def arrowStackColor :
    ∀ (P : List (Ordinal.{u}×C)), Rank (arrowStackHeight P)→C
  | [],r=>False.elim (not_lt_zero (show r.1<0 from r.2))
  | (e,s)::P,r=>
    if h : (ω : Ordinal.{u})^e≤r.1 then
      arrowStackColor P (rankAppendCutoff ((ω : Ordinal.{u})^e) (arrowStackHeight P) r h)
    else s

omit [DecidableEq C] in
theorem arrowStackColor_left (P : List (Ordinal.{u}×C)) (e : Ordinal.{u})
    (s : C) (r : Rank ((ω : Ordinal.{u})^e)) :
    arrowStackColor ((e,s)::P) (rankAppendLeft _ (arrowStackHeight P) r)=s := by
  let l := (ω : Ordinal.{u})^e
  change (if h : l≤(rankAppendLeft l (arrowStackHeight P) r).1 then
    arrowStackColor P (rankAppendCutoff l (arrowStackHeight P) (rankAppendLeft l (arrowStackHeight P) r) h)
    else s)=s
  have h : ¬l≤(rankAppendLeft l (arrowStackHeight P) r).1 := not_le_of_gt r.2
  rw [dite_eq_right h]

omit [DecidableEq C] in
theorem arrowStackColor_right (P : List (Ordinal.{u}×C)) (e : Ordinal.{u})
    (s : C) (r : Rank (arrowStackHeight P)) :
    arrowStackColor ((e,s)::P) (rankAppendRight ((ω : Ordinal.{u})^e) _ r)=arrowStackColor P r := by
  let l := (ω : Ordinal.{u})^e
  change (if h : l≤(rankAppendRight l (arrowStackHeight P) r).1 then
    arrowStackColor P (rankAppendCutoff l (arrowStackHeight P) (rankAppendRight l (arrowStackHeight P) r) h)
    else s)=arrowStackColor P r
  have h : l≤(rankAppendRight l (arrowStackHeight P) r).1 := le_self_add
  rw [dite_eq_left h]
  apply congrArg (arrowStackColor P)
  apply Subtype.ext
  exact Ordinal.add_sub_cancel _ _

theorem arrowStackColor_exact (P : List (Ordinal.{u}×C)) (t : C) :
    ∃ g : Rank (sums (arrowBlocks P t)) ↪o Rank (arrowStackHeight P),
      ∀ r,arrowStackColor P r=t ↔ r∈range g := by
  induction P with
  | nil =>
    have empty (r : Rank (sums (arrowBlocks ([] : List (Ordinal.{u}×C)) t))) : False :=
      not_lt_zero (show r.1<0 from r.2)
    refine ⟨OrderEmbedding.ofStrictMono (fun r=>(empty r).elim) (fun r=> (empty r).elim),fun r=>?_⟩
    exact False.elim (not_lt_zero (show r.1<0 from r.2))
  | cons hd P ih =>
    obtain ⟨e,s⟩ := hd
    obtain ⟨k,hk⟩ := ih
    by_cases hst : s=t
    · subst s
      rw [arrowBlocks_cons e t t P,ite_eq_left rfl,sums_cons]
      let l := (ω : Ordinal.{u})^e
      let g := OrderEmbedding.ofStrictMono (rankAppendFun (id (α:=Rank l)) k)
        (rankAppendFun_strict _ _ strictMono_id k.strictMono)
      refine ⟨g,fun r=>?_⟩
      by_cases hr : r.1<l
      · let x : Rank l := ⟨r.1,hr⟩
        have hR : rankAppendLeft l (arrowStackHeight P) x=r := Subtype.ext rfl
        rw [←hR,arrowStackColor_left]
        exact ⟨fun _=>⟨rankAppendLeft l (sums (arrowBlocks P t)) x,rankAppendFun_left _ _ _⟩,fun _=>rfl⟩
      · have hR := rankAppendCutoff_read (r:=r) (le_of_not_gt hr)
        let y := rankAppendCutoff l (arrowStackHeight P) r (le_of_not_gt hr)
        change rankAppendRight l _ y=r at hR
        rw [←hR,arrowStackColor_right,hk]
        constructor
        · rintro ⟨x,hx⟩
          exact ⟨rankAppendRight l _ x,(rankAppendFun_right _ _ _).trans
            (congrArg (rankAppendRight l (arrowStackHeight P)) hx)⟩
        · rintro ⟨x,hx⟩
          by_cases hxL : x.1<l
          · have hLeft : (g x).1<l := by
              change (rankAppendFun (id (α:=Rank l)) k x).1<l
              rw [rankAppendFun,dite_eq_left hxL]
              exact hxL
            have hRight : l≤(rankAppendRight l (arrowStackHeight P) y).1 := le_self_add
            exact False.elim (hLeft.not_ge (hx.symm ▸ hRight))
          · have he : g x=rankAppendRight l _ (k (rankAppendCutoff l _ x (le_of_not_gt hxL))) := by
              change rankAppendFun (id (α:=Rank l)) k x=_
              rw [rankAppendFun,dite_eq_right hxL]
            have hEq := (rankAppendRight_strict l (arrowStackHeight P)).injective (he.symm.trans hx)
            exact ⟨_,hEq⟩
    · rw [arrowBlocks_cons e s t P,ite_eq_right hst]
      let l := (ω : Ordinal.{u})^e
      let g := OrderEmbedding.ofStrictMono (rankAppendRight l (arrowStackHeight P) ∘ k)
        ((rankAppendRight_strict l (arrowStackHeight P)).comp k.strictMono)
      refine ⟨g,fun r=>?_⟩
      by_cases hr : r.1<l
      · let x : Rank l := ⟨r.1,hr⟩
        have hR : rankAppendLeft l (arrowStackHeight P) x=r := Subtype.ext rfl
        rw [←hR,arrowStackColor_left]
        refine ⟨fun h=>False.elim (hst h),fun ⟨y,hy⟩=>False.elim ?_⟩
        have hRight : l≤(g y).1 := le_self_add
        exact hr.not_ge ((congrArg Subtype.val (hy.trans hR)) ▸ hRight)
      · have hR := rankAppendCutoff_read (r:=r) (le_of_not_gt hr)
        let y := rankAppendCutoff l (arrowStackHeight P) r (le_of_not_gt hr)
        change rankAppendRight l _ y=r at hR
        rw [←hR,arrowStackColor_right,hk]
        exact ⟨fun ⟨x,hx⟩=>⟨x,congrArg (rankAppendRight l (arrowStackHeight P)) hx⟩,
          fun ⟨x,hx⟩=>⟨x,(rankAppendRight_strict l (arrowStackHeight P)).injective hx⟩⟩


end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowStackColor_exact

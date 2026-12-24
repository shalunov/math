import IUPrintedDegreeCNFConcatStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
variable {a b c d : Ordinal.{u}}

def rankAppendLeft (a b : Ordinal.{u}) (r : Rank a) : Rank (a+b) :=
  ⟨r.1,(show r.1<a from r.2).trans_le le_self_add⟩

def rankAppendRight (a b : Ordinal.{u}) (r : Rank b) : Rank (a+b) :=
  ⟨a+r.1,add_lt_add_right r.2 a⟩

def rankAppendCutoff (a b : Ordinal.{u}) (r : Rank (a+b)) (h : a≤r.1) : Rank b :=
  ⟨r.1-a,(Ordinal.sub_lt_of_le h).mpr r.2⟩

theorem rankAppendCutoff_read {r : Rank (a+b)} (h : a≤r.1) :
    rankAppendRight a b (rankAppendCutoff a b r h)=r :=
  Subtype.ext (Ordinal.add_sub_cancel_of_le h)

theorem rankAppendCutoff_strict {r s : Rank (a+b)} (hr : a≤r.1) (hs : a≤s.1) (h : r<s) :
    rankAppendCutoff a b r hr < rankAppendCutoff a b s hs := by
  change r.1-a < s.1-a
  apply (add_lt_add_iff_left a).mp
  rw [Ordinal.add_sub_cancel_of_le hr,Ordinal.add_sub_cancel_of_le hs]
  exact h

def rankAppendFun (l : Rank a→Rank c) (r : Rank b→Rank d) (x : Rank (a+b)) : Rank (c+d) :=
  if h : x.1<a then rankAppendLeft c d (l ⟨x.1,h⟩)
  else rankAppendRight c d (r (rankAppendCutoff a b x (le_of_not_gt h)))

theorem rankAppendFun_left (l : Rank a→Rank c) (r : Rank b→Rank d) (x : Rank a) :
    rankAppendFun l r (rankAppendLeft a b x)=rankAppendLeft c d (l x) := by
  have hx : (rankAppendLeft a b x).1<a := x.2
  rw [rankAppendFun,dite_eq_left hx]
  rfl

theorem rankAppendFun_right (l : Rank a→Rank c) (r : Rank b→Rank d) (x : Rank b) :
    rankAppendFun l r (rankAppendRight a b x)=rankAppendRight c d (r x) := by
  have h : a≤(rankAppendRight a b x).1 := le_self_add
  rw [rankAppendFun,dite_eq_right (not_lt_of_ge h)]
  congr 2
  apply Subtype.ext
  exact Ordinal.add_sub_cancel a x.1

theorem rankAppendFun_strict (l : Rank a→Rank c) (r : Rank b→Rank d)
    (hl : StrictMono l) (hr : StrictMono r) :
    StrictMono (rankAppendFun l r) := by
  intro x y h
  by_cases hx : x.1<a
  · rw [rankAppendFun,dite_eq_left hx,rankAppendFun]
    by_cases hy : y.1<a
    · rw [dite_eq_left hy]
      change (l ⟨x.1,hx⟩).1<(l ⟨y.1,hy⟩).1
      exact hl (show (⟨x.1,hx⟩ : Rank a)<⟨y.1,hy⟩ from h)
    · rw [dite_eq_right hy]
      change (l ⟨x.1,hx⟩).1<c+(r (rankAppendCutoff a b y (le_of_not_gt hy))).1
      exact (show (l ⟨x.1,hx⟩).1<c from (l _).2).trans_le le_self_add
  · have hy : ¬y.1<a := not_lt_of_ge ((le_of_not_gt hx).trans h.le)
    rw [rankAppendFun,dite_eq_right hx,rankAppendFun,dite_eq_right hy]
    change c+(r (rankAppendCutoff a b x (le_of_not_gt hx))).1<c+(r (rankAppendCutoff a b y (le_of_not_gt hy))).1
    apply add_lt_add_right
    exact hr (rankAppendCutoff_strict (le_of_not_gt hx) (le_of_not_gt hy) h)

theorem rankAppendRight_strict (a b : Ordinal.{u}) : StrictMono (rankAppendRight a b) :=
  fun x y h=>add_lt_add_right (show x.1<y.1 from h) a

def SuccessorPosition {a : Ordinal.{u}} (r : Rank a) : Prop := ∃ z : Ordinal.{u},r.1=Order.succ z

theorem successorPosition_appendLeft {r : Rank a} (h : SuccessorPosition r) :
    SuccessorPosition (rankAppendLeft a b r) := h

theorem successorPosition_appendRight {r : Rank b} (h : SuccessorPosition r) :
    SuccessorPosition (rankAppendRight a b r) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨a+z,?_⟩
  change a+r.1=Order.succ (a+z)
  rw [hz,Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]

variable {C : Type v} [DecidableEq C]

def arrowBlocks (L : List (Ordinal.{u}×C)) (s : C) : List Ordinal.{u} :=
  (L.filter (fun p=>decide (p.2=s))).map Prod.fst

theorem arrowBlocks_cons (e : Ordinal.{u}) (s t : C) (L : List (Ordinal.{u}×C)) :
    arrowBlocks ((e,s)::L) t = if s=t then e::arrowBlocks L t else arrowBlocks L t := by
  by_cases h : s=t <;> simp [arrowBlocks,h]

variable [Finite C]

/-- Under any finite coloring, each expanded Cantor block has a single
assigned color, and that color's assigned blocks embed in order, using
only actual successor positions. This keeps the joint assignment, not
just lower bounds for the separate colors. -/
theorem arrow_allocate_successor_blocks (E : List Ordinal.{u}) (hE : ∀ e∈E,0<e)
    (f : Rank (sums E)→C) :
    ∃ L : List (Ordinal.{u}×C),L.map Prod.fst=E ∧ ∀ s,
      ∃ g : Rank (sums (arrowBlocks L s)) ↪o Rank (sums E),
        ∀ r,f (g r)=s ∧ SuccessorPosition (g r) := by
  induction E with
  | nil =>
    refine ⟨[],rfl,fun s=>?_⟩
    have empty (r : Rank (sums (arrowBlocks ([] : List (Ordinal.{u}×C)) s))) : False :=
      not_lt_zero (show r.1<0 from r.2)
    exact ⟨OrderEmbedding.ofStrictMono (fun r=>(empty r).elim) (fun r=> (empty r).elim),
      fun r=>(empty r).elim⟩
  | cons e E ih =>
    let l := (ω : Ordinal.{u})^e
    have hHead : 0<e := hE e List.mem_cons_self
    let fL (x : Rank l) : C := f (rankAppendLeft l (sums E) x)
    let fR (x : Rank (sums E)) : C := f (rankAppendRight l (sums E) x)
    obtain ⟨s,g,hG,hSucc,_⟩ := omega_power_successor_partition e hHead fL
    obtain ⟨L,hL,hR⟩ := ih (fun d hd=>hE d (List.mem_cons_of_mem _ hd)) fR
    refine ⟨(e,s)::L,by simp only [List.map_cons,hL],fun t=>?_⟩
    obtain ⟨k,hK⟩ := hR t
    by_cases ht : s=t
    · subst t
      rw [arrowBlocks_cons e s s L,ite_eq_left rfl,sums_cons]
      let p := OrderEmbedding.ofStrictMono (rankAppendFun g k) (rankAppendFun_strict g k g.strictMono k.strictMono)
      refine ⟨p,fun r=>?_⟩
      change f (rankAppendFun g k r)=s ∧ SuccessorPosition (rankAppendFun g k r)
      by_cases hr : r.1<(ω : Ordinal.{u})^e
      · simp only [rankAppendFun,dite_eq_left hr]
        exact ⟨hG _,successorPosition_appendLeft (hSucc _)⟩
      · simp only [rankAppendFun,dite_eq_right hr]
        exact ⟨(hK _).1,successorPosition_appendRight (hK _).2⟩
    · rw [arrowBlocks_cons e s t L,ite_eq_right ht]
      let p := OrderEmbedding.ofStrictMono (rankAppendRight l (sums E) ∘ k)
        ((rankAppendRight_strict l (sums E)).comp k.strictMono)
      exact ⟨p,fun r=>⟨(hK r).1,successorPosition_appendRight (hK r).2⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrow_allocate_successor_blocks

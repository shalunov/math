import IU4102ClassTransfer
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem leOfSub (H : ZF V) {x y : V} (ox : ord x) (oy : ord y) (h : sub x y) : le x y :=
  (compareOrd H ox oy).elim id (fun k => (irref H y (h y k)).elim)

/-- Non-forward intervals have one class. The forward attaining clause
is used only for u ≤ v; no parametric selection of good classes is made. -/
theorem attainedEither (H : ZF V) {w a L C E Q P u v d : V}
    (ha : ord a) (t : tower w a L C E Q) (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (ou : ord u) (ov : ord v) (ua : le u a) (va : le v a) (l : tail u v d) :
    ∃ A, cls (row Q a) (meet P u) A ∧ emb (row Q d) (cls (el A) (meet P v)) := by
  rcases compareOrd H ou ov with uv|vu
  · exact lo u v d uv va l
  · obtain ⟨c,tc⟩ := tailExists H u ou
    obtain ⟨A,hA,_⟩ := lo u u c (.inr rfl) ua tc
    have dv := reverseTail (ou.1 v vu) l
    have da : le d a := by
      by_cases za : void a
      · exact .inr (ext H fun x => ⟨fun h => (dv x h).elim,fun h => (za x h).elim⟩)
      · exact .inl (emptyBelow H dv ha za)
    have rz := zeroRow H t da dv
    have ac (x : V) (hx : x ∈ A) : row Q a x := by
      obtain ⟨_,_,e⟩ := hA
      exact ((e x).mp hx).1
    obtain ⟨x,hx,e⟩ := hA
    have ax : x ∈ A := (e x).mpr ⟨hx,fun i hi => G.refl i (subOfLe ha ua i hi) x hx⟩
    have eqv := prefixMeet G (subOfLe ha va) ac
    obtain ⟨f,gf,_,_,cl⟩ := classGraph H eqv.1 eqv.2.1 eqv.2.2
    obtain ⟨B,hB⟩ := total gf ax
    exact ⟨A,⟨x,hx,e⟩,singletonEmb H (fun y hy => (rz y).mp hy)
      ((rz d).mpr rfl) (typed gf hB).2⟩

/-- Pull the lower interval witnesses through one common reduction.
Arbitrary classes need only their separate existence of an injection. -/
theorem admissibleFromPullback (H : ZF V) {w a L C E Q P θ R K j m : V}
    (ha : ord a) (t : tower w a L C E Q) (G : PrefixGeometry Q a P)
    (lo : Attained Q P a) (hr : rules R θ) (leg : legal Q a θ R K)
    (h : CutPullback Q a P θ K j m) :
    adm Q a θ R j := by
  have dom := rowSet t.2.2.1 (show le a a from .inr rfl)
  refine ⟨h.1,?_⟩
  intro p S T Z hp rp
  obtain ⟨hs,ht,_⟩ := ruleData hr hp rp
  obtain ⟨u,uS,su⟩ := supExists H ha h.1 S
  obtain ⟨v,vT,sv⟩ := supExists H ha h.1 T
  have ou := ordSup ha h.1 uS
  have ov := ordSup ha h.1 vT
  obtain ⟨d,ld⟩ := tailExists H u ov
  obtain ⟨A,ac,l⟩ := attainedEither H ha t G lo ou ov (leOfSub H ou ha su) (leOfSub H ov ha sv) ld
  obtain ⟨D,dc,b⟩ := classIntervalCarries H G ha leg h hs ht uS vT dom ac
  exact ⟨u,v,d,uS,vT,ld,compose H (compose H l b) (leg.2.2 p S T Z hp rp D dc)⟩

/-- Exactly the printed fixed-observer conclusion, with unresolved
arbitrary-address geometry and actual AD canonization made explicit.
Neither the optimizing family nor a classwise hypothesis is supplied. -/
theorem boundsFromActualGeometry (H : ZF V) {w a L C E Q θ R U X B W P p : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (hr : rules R θ) (oθ : ord θ) (hU : sub U θ)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W' : Presentation w X B W a Q P p) (sim : Simultaneous w X B W a) :
    bounds Q a θ R U := by
  obtain ⟨d,hd,min'⟩ := fixedCostExists H hw ha t hr (U := U)
  have dom := rowSet t.2.2.1 (show le a a from .inr rfl)
  have low (K : V) (k : legal Q a θ R K) : carries Q a K U (row Q d) := by
    obtain ⟨j,m,pull⟩ := commonDescent H G W' sim oθ k dom
    have adm := admissibleFromPullback H ha t G lo hr k pull
    obtain ⟨u,uU,su⟩ := supExists H ha pull.1 U
    obtain ⟨e,te⟩ := tailExists H u ha
    have ce : cost Q a θ R U e := ⟨j,u,adm,uU,te⟩
    have oe := ordSup ha pull.1 uU
    obtain ⟨A,ac,l⟩ := lowerTail H G (leOfSub H oe ha su) lo te
    obtain ⟨D,dc,b⟩ := classCarries H pull hU uU dom ac
    have m' := rowMono H t lad ha hw (inhabitedCodes H hw t ha G lo) (min' e ce) (costLe H ha ce)
    exact ⟨D,dc,compose H (compose H m' l) b⟩
  obtain ⟨k,u,ad,uk,td⟩ := hd
  obtain ⟨K,kK,up⟩ := fixedVectorUpperOfGeometry H ha t hr G ad
  have every A (cl : cls (row Q a) (meet K U) A) : emb (el A) (row Q d) :=
    up U hU u d uk td A cl
  refine ⟨d,⟨k,u,ad,uk,td⟩,min',low,⟨K,kK,every⟩,?_⟩
  intro Y
  constructor
  · intro h
    obtain ⟨A,ac,l⟩ := h K kK
    exact compose H l (every A ac)
  · intro e k' lk
    obtain ⟨A,ac,b⟩ := low k' lk
    exact ⟨A,ac,compose H e b⟩

end IU4102.Native

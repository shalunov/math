import IUEndUniversalAtomicCases
import IUEndUniversalThresholdNecessary

open Set Function Ordinal Order MeasureTheory Topology Cardinal
open scoped Classical Topology ENNReal Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v f g o t

def EndUniversalSharedQuota {X : Type f} [MeasurableSpace X]
    {Z : Type g} [MeasurableSpace Z] {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (F : Setoid Z) (E : Setoid X) (K : J→Setoid X) (e : X→FairTape)
    (U : Set J) (ε : J→unitInterval) (C : EndUniversalCalibration Ω) : Prop :=
  ∃ (r : Z→X) (μ : Measure Ω),Measurable r ∧ (∀ x y,F.r x y↔E.r (r x) (r y)) ∧ μ∈C.Q ∧
    ∀ i∈U,∀ z,endUniversal_scaledQuota C.mass (ε i) (μ (endUniversal_classReadout C (K i) e (r z)))

theorem endUniversal_quotientBorelCode {Z : Type g} [MeasurableSpace Z] (F : Setoid Z)
    (mF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    {P : Type t} [MeasurableSpace P] [Countable P] (f : Quotient F ↪ P) :
    ∃ k : Z→P,Measurable k ∧ ∀ x y,F.r x y↔k x=k y := by
  let k (z : Z) := f (Quotient.mk F z)
  have iff (x y : Z) : F.r x y↔k x=k y :=
    ⟨fun h=>congrArg f (Quotient.sound h),fun h=>Quotient.exact (f.injective h)⟩
  refine ⟨k,measurable_to_countable' (fun p=>?_),iff⟩
  by_cases h : ∃ z,k z=p
  · obtain ⟨z,hz⟩ := h
    have E : k ⁻¹' {p}={x | F.r x z} := by
      ext x
      exact ⟨fun xh=>(iff x z).2 ((mem_singleton_iff.1 xh).trans hz.symm),
        fun hx=>mem_singleton_iff.2 (((iff x z).1 hx).trans hz)⟩
    rw [E]
    exact (measurable_id.prodMk measurable_const) mF
  · have E : k ⁻¹' {p}=∅ := Set.eq_empty_iff_forall_notMem.2 (fun x hx=>h ⟨x,mem_singleton_iff.1 hx⟩)
    rw [E]
    exact MeasurableSet.empty

theorem endUniversal_exists_fin_of_no_next {α : Type g} (M : ℕ)
    (h : ¬Nonempty (Fin (M+1) ↪ α)) : Nonempty (α ↪ Fin M) := by
  have h' : #(α)<(M : Cardinal.{g})+1 := by
    apply lt_of_not_ge
    intro le
    apply h
    apply (Cardinal.lift_mk_le.{0,0,g}).1
    simpa only [Cardinal.mk_fin,Cardinal.lift_natCast,Cardinal.lift_id',Cardinal.lift_add,Cardinal.lift_one,Nat.cast_add,Nat.cast_one] using le
  apply (Cardinal.lift_mk_le.{0,g,0}).1
  simpa only [Cardinal.lift_id',Cardinal.mk_fin,Cardinal.lift_natCast] using
    (Cardinal.lt_natCast_add_one_iff.1 h')

def endUniversal_numberAtom (n : ℕ) : FairTape :=
  fun m=>if m=n then true else false

theorem endUniversal_numberAtom_injective : Injective endUniversal_numberAtom := by
  intro n m h
  have e := congrFun h n
  by_contra neq
  simp [endUniversal_numberAtom,neq] at e

theorem endUniversal_numberAtom_in_denseWords (n : ℕ) :
    ∃ k,endUniversal_denseWords k=endUniversal_numberAtom n := by
  obtain ⟨k,hk⟩ := endUniversal_wordSeq_surjective ⟨n+1,fun i=>endUniversal_numberAtom n i.1⟩
  refine ⟨k,funext fun j=>?_⟩
  unfold endUniversal_denseWords
  rw [hk]
  by_cases hj : j<n+1
  · simp [endUniversal_wordBranch,hj]
  · have neq : j≠n := fun h=>hj (h.symm ▸ Nat.lt_succ_self n)
    simp [endUniversal_wordBranch,hj,endUniversal_numberAtom,neq]

/-- A terminal quantitative system with at least one cofinal finite cap.
This is the least finite cap, not the largest or a uniform bound at a
single index. Keep its smaller-cap cuts in one proper prefix. -/
theorem endUniversal_calibrated_terminal_finite
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
    {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (E : Setoid X) (F : Setoid Z) (mF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (K : J→Setoid X) (mK : ∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2})
    (e : X→FairTape) (he : MeasurableEmbedding e) (C : EndUniversalCalibration Ω)
    (g : ActualDiagram M→X) (ge : ∀ x y,ActualPrefix M a x y↔E.r (g x) (g y))
    (U : Set J) (j l : J→Ordinal.{u}) (hj : ∀ i,j i≤a) (hl : ∀ i,l i≤j i)
    (gK : ∀ i x y,(K i).r (g x) (g y)↔ActualPrefix M (l i) x y) (ε : J→unitInterval)
    (caps : ∀ m,Chapter1.cut j (EndUniversalBelowCap U ε (m+1))=a →
      ¬Nonempty (Fin (m+1) ↪ Quotient F))
    (existsFin : ∃ m,Chapter1.cut j (EndUniversalBelowCap U ε (m+1))=a) :
    EndUniversalSharedQuota F E K e U ε C := by
  classical
  let m := Nat.find existsFin
  have hi := Nat.find_spec existsFin
  have mpos : 0<m := by
    by_contra h
    have z : m=0 := Nat.eq_zero_of_not_pos h
    have empty : EndUniversalBelowCap U ε (m+1)=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro i ⟨_,k,cap,lw⟩
      obtain ⟨hp,hk⟩ := endUniversal_cap_some (ε i) cap
      have one : (1:ℝ)≤ 1/(ε i).val := (le_div_iff₀ hp).2 (by simpa using (ε i).property.2)
      have p : 1≤k := hk.symm ▸ Nat.le_floor (show ((1:ℕ):ℝ) ≤ 1/(ε i).val from by simpa using one)
      exact (show ¬ k<1 from not_lt.mpr p) (by simpa only [z,zero_add] using lw)
    change Chapter1.cut j (EndUniversalBelowCap U ε (m+1))=a at hi
    rw [empty,Chapter1.cut_empty] at hi
    exact ha.ne' hi.symm
  let γ := Chapter1.cut j (EndUniversalBelowCap U ε m)
  have hγ : γ<a := by
    by_contra h
    have eq : γ=a := le_antisymm (Chapter1.cut_le_height hj _) (le_of_not_gt h)
    have hp : m-1+1=m := Nat.sub_add_cancel mpos
    have nlt : m-1<Nat.find existsFin := Nat.sub_lt mpos Nat.zero_lt_one
    apply (Nat.find_min existsFin nlt)
    rw [hp]
    exact eq
  obtain ⟨emb⟩ := endUniversal_exists_fin_of_no_next m (caps m hi)
  obtain ⟨code,mCode,cRel⟩ := endUniversal_quotientBorelCode F mF emb
  obtain ⟨center,h,_,hRel,hPrefix⟩ := endUniversal_BorelCantor_in_one_prefix hc M γ hγ
  let p (i : Fin m) := g (h (endUniversal_numberAtom i.val))
  have pe (x y : Fin m) : E.r (p x) (p y)↔x=y := by
    change E.r (g (h (endUniversal_numberAtom x.val))) (g (h (endUniversal_numberAtom y.val))) ↔ x=y
    rw [← ge,hRel]
    exact ⟨fun h=>Fin.ext (endUniversal_numberAtom_injective h),fun h=>congrArg (fun x : Fin m=>endUniversal_numberAtom x.val) h⟩
  have low (i : J) (hi : i∈U) (k : ℕ) (cap : endUniversal_NatCap (ε i)=some k) (small : k<m) :
      ∀ a b,(K i).r (p a) (p b) := by
    intro x y
    have bound : j i≤γ := (Chapter1.cut_le_iff hj _).1 le_rfl i ⟨hi,k,cap,small⟩
    have hEq := prefixEquivalence M.L hc (printedDiagramSpec M.schedule) γ
    have same : ActualPrefix M γ (h (endUniversal_numberAtom x.val)) (h (endUniversal_numberAtom y.val)) :=
      hEq.trans (hEq.symm (hPrefix _)) (hPrefix _)
    exact (gK i _ _).2 (fun r hr=>same r (hr.trans_le ((hl i).trans bound)))
  obtain ⟨μ,hμ,score⟩ := endUniversal_finite_atomic_mixture C K e he mK U ε mpos p low
  exact ⟨p∘code,μ,(measurable_of_countable p).comp mCode,
    fun x y=>(cRel x y).trans (pe _ _).symm,hμ,fun i hi z=>score i hi (code z)⟩


/-- Remaining terminal case. Without a cofinal finite cap, at a
successor the finite quotas are all handled by one predecessor prefix.
At a limit use the actual calibrated phase, restricting to its atoms
only when an original terminal observation exists. -/
theorem endUniversal_calibrated_terminal_noFinite
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
    {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (E : Setoid X) (F : Setoid Z) (mF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (K : J→Setoid X) (mK : ∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2})
    (e : X→FairTape) (he : MeasurableEmbedding e) (C : EndUniversalCalibration Ω)
    (g : ActualDiagram M→X) (mg : Measurable g)
    (ge : ∀ x y,ActualPrefix M a x y↔E.r (g x) (g y))
    (U : Set J) (j l : J→Ordinal.{u}) (hj : ∀ i,j i≤a) (hl : ∀ i,l i≤j i)
    (gK : ∀ i x y,(K i).r (g x) (g y)↔ActualPrefix M (l i) x y) (ε : J→unitInterval)
    (top : Chapter1.cut j U=a)
    (smooth : Chapter1.Reduces F.r Cantor.rel)
    (hcount : (∃ i∈U,j i=a)→Countable (Quotient F))
    (noFiniteCofinal : ∀ m,Chapter1.cut j (EndUniversalBelowCap U ε m)<a) :
    EndUniversalSharedQuota F E K e U ε C := by
  classical
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with hzero | ⟨γ,hγ⟩ | limit
  · exact (ha.ne' hzero).elim
  · rw [Order.succ_eq_add_one] at hγ
    have γa : γ<a := hγ ▸ (by simpa only [Order.succ_eq_add_one] using Order.lt_succ γ)
    have pre (i : J) (nTop : j i≠a) : j i≤γ := by
      have lt : j i<a := lt_of_le_of_ne (hj i) nTop
      exact Order.lt_succ_iff.1 (by simpa only [Order.succ_eq_add_one,hγ] using lt)
    have term : ∃ i∈U,j i=a := by
      by_contra h
      have bounds : ∀ i∈U,j i≤γ := fun i hi=>pre i (fun e=>h ⟨i,hi,e⟩)
      have le := (Chapter1.cut_le_iff hj U).2 bounds
      rw [top] at le
      exact γa.not_ge le
    let _ := hcount term
    obtain ⟨f,fInj⟩ := exists_injective_nat (Quotient F)
    obtain ⟨code,mCode,cRel⟩ := endUniversal_quotientBorelCode F mF ⟨f,fInj⟩
    obtain ⟨center,h,_,hRel,hPrefix⟩ := endUniversal_BorelCantor_in_one_prefix hc M γ γa
    let p (i : ℕ) := g (h (endUniversal_numberAtom i))
    have pe (x y : ℕ) : E.r (p x) (p y)↔x=y := by
      change E.r (g (h (endUniversal_numberAtom x))) (g (h (endUniversal_numberAtom y))) ↔ x=y
      rw [← ge,hRel]
      exact ⟨fun h=>endUniversal_numberAtom_injective h,congrArg endUniversal_numberAtom⟩
    have low (i : J) (hi : i∈U) (pos : (ε i).val≠0) : ∀ x y,(K i).r (p x) (p y) := by
      intro x y
      have jl : j i≤γ := pre i (fun last=>by
        let m := Nat.floor (1/(ε i).val)
        have cap : endUniversal_NatCap (ε i)=some m := by simp [endUniversal_NatCap,pos,m]
        have low : i∈EndUniversalBelowCap U ε (m+1) := ⟨hi,m,cap,Nat.lt_succ_self m⟩
        have le : j i≤Chapter1.cut j (EndUniversalBelowCap U ε (m+1)) :=
          (Chapter1.cut_le_iff hj _).1 le_rfl i low
        rw [last] at le
        exact (noFiniteCofinal (m+1)).not_ge le)
      have e := prefixEquivalence M.L hc (printedDiagramSpec M.schedule) γ
      have same : ActualPrefix M γ (h (endUniversal_numberAtom x)) (h (endUniversal_numberAtom y)) :=
        e.trans (e.symm (hPrefix _)) (hPrefix _)
      exact (gK i _ _).2 (fun r hr=>same r (hr.trans_le ((hl i).trans jl)))
    obtain ⟨μ,hμ,score⟩ := endUniversal_countable_atomic_mixture C K e he mK U ε p low
    exact ⟨p∘code,μ,(measurable_of_countable p).comp mCode,
      fun x y=>(cRel x y).trans (pe _ _).symm,hμ,fun i hi z=>score i hi (code z)⟩
  · have localNo (m : ℕ) : Chapter1.cut l (EndUniversalBelowCap U ε m)<a := by
      apply lt_of_le_of_lt ?_ (noFiniteCofinal m)
      exact (Chapter1.cut_le_iff (fun i=>(hl i).trans (hj i)) _).2
        (fun i hi=>(hl i).trans ((Chapter1.cut_le_iff hj _).1 le_rfl i hi))
    obtain ⟨h,μ,mh,hRel,hμ,hProp,hAtom⟩ :=
      endUniversal_calibrated_limit_phase M.L hc limit (printedDiagramSpec M.schedule) U E K
        mK e he g mg ge l (fun i=>(hl i).trans (hj i)) gK ε localNo C
    by_cases term : ∃ i∈U,j i=a
    · let _ := hcount term
      obtain ⟨f,fi⟩ := exists_injective_nat (Quotient F)
      obtain ⟨q,mq,hq⟩ := endUniversal_quotientBorelCode F mF ⟨f,fi⟩
      let r := h∘endUniversal_numberAtom∘q
      refine ⟨r,μ,mh.comp ((measurable_of_countable endUniversal_numberAtom).comp mq),
        fun x y=>(hq x y).trans ?_,hμ,?_⟩
      · change q x=q y ↔ E.r (h (endUniversal_numberAtom (q x))) (h (endUniversal_numberAtom (q y)))
        exact ⟨fun p=>by rw [p],fun p=>endUniversal_numberAtom_injective ((hRel _ _).1 p)⟩
      · intro i hi z
        rcases lt_or_eq_of_le ((hl i).trans (hj i)) with lt | eq
        · exact hProp i hi lt _
        · obtain ⟨n,hn⟩ := endUniversal_numberAtom_in_denseWords (q z)
          change endUniversal_scaledQuota C.mass (ε i)
            (μ (endUniversal_classReadout C (K i) e (h (endUniversal_numberAtom (q z)))))
          rw [← hn]
          exact hAtom i hi eq n
    · obtain ⟨code,mCode,cRel⟩ := smooth
      exact ⟨h∘code,μ,mh.comp mCode,fun x y=>(cRel x y).trans (hRel _ _).symm,hμ,
        fun i hi z=>hProp i hi ((hl i).trans_lt (lt_of_le_of_ne (hj i) (fun e=>term ⟨i,hi,e⟩))) (code z)⟩

#print axioms endUniversal_calibrated_terminal_noFinite

#print axioms endUniversal_calibrated_terminal_finite
end
end InvariantsUniversality.Chapter18

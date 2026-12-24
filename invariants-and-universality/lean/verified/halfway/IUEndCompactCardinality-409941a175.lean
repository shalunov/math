import IUEndCompactPhysical
import IUEndCompactUniversalTree

open Set Function Ordinal Cardinal MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u

private def endCompactFlattenBranch (p : EndCompactBranch) : EndCompactReal :=
  endCompactJoinInput (fun k=>(p k).1) (fun k=>(p k).2)

private theorem endCompactFlattenBranch_injective : Injective endCompactFlattenBranch := by
  intro p q e
  have a := congrArg endCompactEven e
  have b := congrArg endCompactOdd e
  simp only [endCompactFlattenBranch,endCompact_join_even] at a
  simp only [endCompactFlattenBranch,endCompact_join_odd] at b
  funext k
  exact Prod.ext (congrFun a k) (congrFun b k)

/-- Use the already checked binary branch splitter through interleaving.
A split bit gives incompatible ordered-pair letters at its half-depth;
only monotonicity of the half-depths is needed. -/
theorem endCompact_split_infinite_branches {A : Set EndCompactBranch} (hA : A.Infinite) :
    ∃ (x : ℕ→EndCompactBranch) (l : ℕ→ℕ),Monotone l ∧
      (∀ n,x n∈A) ∧ ∀ n m,n<m→x n (l n)≠x m (l n) := by
  have inff := hA.image endCompactFlattenBranch_injective.injOn
  obtain ⟨p,b,k,ki,hb,neq,eq⟩ := endNumber_infinite_branches_split inff
  choose x hx he using hb
  refine ⟨x,fun n=>k n/2,fun n m le=>Nat.div_le_div_right (ki.monotone le),hx,fun n m nm e=>?_⟩
  apply neq n
  rw [← eq n m nm,← he n,← he m]
  change (if k n%2=0 then (x n (k n/2)).1 else (x n (k n/2)).2) =
    (if k n%2=0 then (x m (k n/2)).1 else (x m (k n/2)).2)
  rw [e]

theorem endCompact_finitely_many_reached
    {ell : Ordinal.{u}} (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ k<ell,∃ n,k<r n) (v : EndCompactNode→Ordinal.{u}) (hv : ∀ t,v t<ell)
    (ant : ∀ A,EndCompactAntichain A→cut v A<ell) :
    {p : EndCompactBranch | cut v (endCompactBranchNodes p)=ell}.Finite := by
  by_contra inf
  let G := {p : EndCompactBranch | cut v (endCompactBranchNodes p)=ell}
  obtain ⟨x,k,inc,hx,sep⟩ := endCompact_split_infinite_branches (A:=G) inf
  have node (n : ℕ) : ∃ l,k n<l ∧ r n<v (endCompactWord (x n) l) := by
    let score (l : Fin (k n+1)) := v (endCompactWord (x n) l.val)
    obtain ⟨d,hd⟩ := Finite.exists_max score
    let b := max (r n) (score d)
    have bl : b<ell := max_lt (hr n) (hv _)
    have ex : ∃ t∈endCompactBranchNodes (x n),b<v t := by
      by_contra! h
      have le := (cut_le_iff (fun t=>(hv t).le) (endCompactBranchNodes (x n))).2 h
      have eq : cut v (endCompactBranchNodes (x n))=ell := hx n
      exact bl.not_ge (eq ▸ le)
    obtain ⟨_,⟨l,rfl⟩,lt⟩ := ex
    refine ⟨l,?_,(le_max_left _ _).trans_lt lt⟩
    by_contra! h
    have le : v (endCompactWord (x n) l)≤score d := hd ⟨l,Nat.lt_succ_of_le h⟩
    exact lt.not_ge (le.trans (le_max_right _ _))
  choose l hl high using node
  let w (n : ℕ) := endCompactWord (x n) (l n)
  have bad (n m : ℕ) (nm : n<m) : ¬w n <+: w m ∧ ¬w m <+: w n := by
    have a : k n<(w n).length := by simpa only [w,endCompactWord_length] using hl n
    have b : k n<(w m).length := by
      simpa only [w,endCompactWord_length] using (inc nm.le).trans_lt (hl m)
    constructor
    · intro h
      have e := h.getElem a
      rw [endCompactWord_get,endCompactWord_get] at e
      exact sep n m nm e
    · intro h
      have e := h.getElem b
      rw [endCompactWord_get,endCompactWord_get] at e
      exact sep n m nm e.symm
  have anti : EndCompactAntichain (range w) := by
    rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩ h
    rcases lt_trichotomy n m with h'|h'|h'
    · exact ((bad n m h').1 h).elim
    · rw [h']
    · exact ((bad m n h').2 h).elim
  have lt := ant (range w) anti
  obtain ⟨n,hn⟩ := cof _ lt
  exact (hn.trans (high n)).not_ge (le_cut (fun t=>(hv t).le) (mem_range_self n))

theorem endCompact_live_cover_lower
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ k<ell,∃ n,k<r n)
    {Q₀ : Set (EndCompactBranch×EndCompactBaire)} (hQ : IsClosed Q₀)
    (many : (EndCompactLiveBranches Q₀).Infinite)
    {W : Type (u+1)} (j : W→EndCompactNode→Ordinal.{u})
    (cover : EndNumberCover (a:=a) L (endCompactRuleS (A:=endCompactFullBank Q₀))
      endCompactRuleT (endCompactRuleQ L ell r) j) :
    Cardinal.lift.{u+1} (Cardinal.mk ↑(EndCompactLiveBranches Q₀))≤Cardinal.mk W := by
  let A := endCompactFullBank Q₀
  let S := endCompactRuleS (A:=A)
  let T := endCompactRuleT (A:=A)
  let Q := endCompactRuleQ L ell r (A:=A)
  let Γ := EndCompactLiveBranches Q₀
  have weak (b : Ordinal.{u}) (h : b<ell) : ∃ n,b≤r n := by
    obtain ⟨n,h⟩ := cof b h
    exact ⟨n,h.le⟩
  have fe := endCompact_admissible_physical hc le pos L r hr weak A
  have admiss (k : W) := (fe (j k)).1 (cover.1 k)
  let G (k : W) := {p : EndCompactBranch | cut (j k) (endCompactBranchNodes p)=ell}
  have gf (k : W) : (G k).Finite := by
    apply endCompact_finitely_many_reached r hr cof _ (endCompact_admissible_singleton_strict (admiss k))
    intro D hD
    let u : EndCompactBankSpace := fun t=>decide (t∈D)
    have eq : endCompactReadBank u=D := by ext; simp [endCompactReadBank,u]
    have ac : EndCompactAntichain (endCompactReadBank u) := eq.symm ▸ hD
    have h := (admiss k).2 u (Or.inr ac)
    rwa [eq] at h
  have each (x : Γ) : ∃ k,x.val∈G k := by
    let U := endCompactBranchNodes x.val
    have i : U.Infinite := infinite_range_of_injective (fun m n e=>by
      simpa only [endCompactWord_length] using congrArg List.length e)
    have i' : (U∩endCompactBranchNodes x.val).Infinite := by
      change (U∩U).Infinite
      simpa only [inter_self] using i
    have z := (endCompact_bank_threshold hQ le pos r hr mono cof U).2
      ⟨x.val,x.property,i'⟩
    obtain ⟨v,hv,hit⟩ := z
    have rlt : ResidualCut a L S T Q U<a :=
      ((minResidual_le ((fe v).2 hv) a U).trans (tail_antitone a hit)).trans_lt drop
    obtain ⟨k,hk⟩ := cover.2 U
    refine ⟨k,?_⟩
    have upper : cut (j k) U≤ell :=
      cut_le_height (fun t=>(endCompact_admissible_singleton_strict (admiss k) t).le) U
    refine upper.antisymm (le_of_not_gt fun h=>?_ )
    exact rlt.ne' ((first _ h).symm.trans hk)
  choose pick hPick using each
  let through (x : Γ) : Σ k : W,↑(G k) := ⟨pick x,⟨x.val,hPick x⟩⟩
  have through_inj : Injective through :=
    fun _ _ e=>Subtype.ext (congrArg (fun q : Σ k : W,↑(G k)=>q.2.val) e)
  let _ : ∀ k,Finite ↑(G k) := fun k=>(gf k).to_subtype
  have winf : Infinite W := by
    apply not_finite_iff_infinite.1
    intro h
    let _ : Finite W := h
    let _ : Infinite ↑Γ := many.to_subtype
    exact Finite.false (Finite.of_injective through through_inj)
  have encE (k : W) := Countable.exists_injective_nat ↑(G k)
  choose enc einj using encE
  let read (x : Σ k : W,↑(G k)) : W×ℕ := ⟨x.1,enc x.1 x.2⟩
  have read_inj : Injective read := by
    rintro ⟨k,x⟩ ⟨l,y⟩ e
    have kl : k=l := congrArg Prod.fst e
    subst l
    exact congrArg (Sigma.mk k) (einj k (congrArg Prod.snd e))
  let f : ULift.{u+1} ↑Γ→W×ℕ := read∘through∘ULift.down
  have fInj : Injective f := read_inj.comp (through_inj.comp ULift.down_injective)
  have size := Cardinal.mk_le_of_injective fInj
  have wle : ℵ₀≤Cardinal.mk W := le_of_not_gt fun h=>Finite.not_infinite (Cardinal.mk_lt_aleph0_iff.1 h) winf
  rw [Cardinal.mk_uLift,Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0,
    Cardinal.mul_eq_left wle wle Cardinal.aleph0_ne_zero] at size
  exact size

theorem endCompact_universal_live_continuum :
    Cardinal.mk ↑(EndCompactLiveBranches endCompactUniversalQ)=Cardinal.continuum := by
  let Γ := EndCompactLiveBranches endCompactUniversalQ
  have e : Cardinal.mk EndCompactReal=Cardinal.continuum :=
    InvariantsUniversality.Chapter4.Interval.endMenu_continuum_cardinal
  apply le_antisymm
  · exact (Cardinal.mk_le_of_injective (endCompactFlattenBranch_injective.comp
      (show Injective (Subtype.val : Γ→EndCompactBranch) from Subtype.val_injective))).trans_eq e
  · let f (y : EndCompactReal) : Γ := ⟨fun k=>(false,y k),endCompact_empty_code_live y⟩
    have fi : Injective f := by
      intro y z h
      funext k
      exact congrArg (fun v : Γ=>(v.val k).2) h
    exact e.symm.trans_le (Cardinal.mk_le_of_injective fi)

theorem endCompact_universal_count_exact
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ k<ell,∃ n,k<r n) :
    endNumberMinimum (a:=a) L (endCompactRuleS (A:=endCompactFullBank endCompactUniversalQ))
      endCompactRuleT (endCompactRuleQ L ell r)=Cardinal.continuum := by
  let A := endCompactFullBank endCompactUniversalQ
  let S := endCompactRuleS (A:=A)
  let T := endCompactRuleT (A:=A)
  let Q := endCompactRuleQ L ell r (A:=A)
  let _ : ∀ _ : A,Nonempty (EndCompactStrictSpace L ell r) := fun _=>endCompactRuleQ_nonempty L ell r
  have reflex : ∀ i x,Q i x x := fun i=> (endCompactRuleQ_equiv L ell r i).refl
  have least := endNumberMinimum_isLeast (a:=a) L S T Q reflex
  obtain ⟨W,_,eq,j,cover⟩ := least.1
  have many : (EndCompactLiveBranches endCompactUniversalQ).Infinite := by
    intro h
    have lt := Cardinal.mk_lt_aleph0_iff.2 h.to_subtype
    rw [endCompact_universal_live_continuum] at lt
    exact Cardinal.aleph0_lt_continuum.asymm lt
  have low := endCompact_live_cover_lower hc le pos drop first L r hr mono cof
    endCompactUniversalQ_closed many j cover
  rw [endCompact_universal_live_continuum,Cardinal.lift_continuum,eq] at low
  exact (endNumberMinimum_le_continuum hc L S T Q reflex).antisymm low

#print axioms endCompact_finitely_many_reached
#print axioms endCompact_universal_count_exact
end
end InvariantsUniversality.Chapter18

import IUEndCompactThreshold

open Set Filter Function Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section

abbrev EndCompactReal := ℕ→Bool
abbrev EndCompactBaire := ℕ→ℕ
abbrev EndCompactTrace := List (EndCompactLetter×ℕ)

def endCompactTrace (p : EndCompactBranch×EndCompactBaire) (n : ℕ) : EndCompactTrace :=
  List.ofFn (fun k : Fin n=>(p.1 k.val,p.2 k.val))

theorem endCompactTrace_len (p : EndCompactBranch×EndCompactBaire) (n : ℕ) :
    (endCompactTrace p n).length=n := List.length_ofFn

theorem endCompactTrace_get (p : EndCompactBranch×EndCompactBaire) (n k : ℕ)
    (h : k<(endCompactTrace p n).length) :
    (endCompactTrace p n)[k]=(p.1 k,p.2 k) := List.getElem_ofFn h

theorem endCompactTraceCode_continuous (n : ℕ) :
    Continuous (fun p=>Encodable.encode (endCompactTrace p n)) := by
  have c : Continuous (fun p : EndCompactBranch×EndCompactBaire=>fun k : Fin n=>(p.1 k.val,p.2 k.val)) :=
    continuous_pi fun k=>((continuous_apply k.val).comp continuous_fst).prodMk
      ((continuous_apply k.val).comp continuous_snd)
  have d : Continuous (fun x : Fin n→EndCompactLetter×ℕ=>Encodable.encode (List.ofFn x)) :=
    continuous_of_discreteTopology
  exact d.comp c

/-- The characteristic function of the finite traces appearing in a
closed set, coded as one actual binary real. -/
def endCompactCodeClosed (C : Set (EndCompactBranch×EndCompactBaire)) : EndCompactReal :=
  fun k=>decide (∃ p∈C,∃ n,Encodable.encode (endCompactTrace p n)=k)

theorem endCompact_codeClosed_exact {C : Set (EndCompactBranch×EndCompactBaire)} (hC : IsClosed C)
    (p : EndCompactBranch×EndCompactBaire) :
    p∈C ↔ ∀ n,endCompactCodeClosed C (Encodable.encode (endCompactTrace p n))=true := by
  constructor
  · intro hp n
    exact decide_eq_true ⟨p,hp,n,rfl⟩
  · intro hh
    have hs (n : ℕ) : ∃ q∈C,endCompactTrace q n=endCompactTrace p n := by
      obtain ⟨q,hq,m,hm⟩ := of_decide_eq_true (hh n)
      have eq := Encodable.encode_injective hm
      have mn : m=n := by simpa only [endCompactTrace_len] using congrArg List.length eq
      exact ⟨q,hq,mn ▸ eq⟩
    choose q hq eq using hs
    have coord (k : ℕ) : ∀ᶠ n in atTop,((q n).1 k,(q n).2 k)=(p.1 k,p.2 k) := by
      apply eventually_atTop.2
      refine ⟨k+1,fun n hn=>?_⟩
      have h : k<(endCompactTrace (q n) n).length := by
        simpa only [endCompactTrace_len] using Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
      have e := List.getElem_of_eq (eq n) h
      rwa [endCompactTrace_get,endCompactTrace_get] at e
    have one : Tendsto (fun n=>(q n).1) atTop (𝓝 p.1) := by
      refine tendsto_pi_nhds.2 fun k=>?_
      rw [nhds_discrete EndCompactLetter]
      exact tendsto_pure.2 ((coord k).mono (fun _ h=>congrArg Prod.fst h))
    have two : Tendsto (fun n=>(q n).2) atTop (𝓝 p.2) := by
      refine tendsto_pi_nhds.2 fun k=>?_
      rw [nhds_discrete ℕ]
      exact tendsto_pure.2 ((coord k).mono (fun _ h=>congrArg Prod.snd h))
    exact hC.mem_of_tendsto (one.prodMk_nhds two) (Eventually.of_forall hq)

def endCompactEven (p : EndCompactReal) (k : ℕ) : Bool := p (2*k)
def endCompactOdd (p : EndCompactReal) (k : ℕ) : Bool := p (2*k+1)

def endCompactJoinInput (c x : EndCompactReal) (k : ℕ) : Bool :=
  if k%2=0 then c (k/2) else x (k/2)

theorem endCompact_join_even (c x : EndCompactReal) : endCompactEven (endCompactJoinInput c x)=c := by
  funext k
  unfold endCompactEven endCompactJoinInput
  rw [ite_eq_left (show (2*k)%2=0 by omega),show (2*k)/2=k by omega]

theorem endCompact_join_odd (c x : EndCompactReal) : endCompactOdd (endCompactJoinInput c x)=x := by
  funext k
  unfold endCompactOdd endCompactJoinInput
  rw [ite_eq_right (show ¬(2*k+1)%2=0 by omega),show (2*k+1)/2=k by omega]

theorem endCompact_join_continuous (c : EndCompactReal) :
    Continuous (endCompactJoinInput c) := by
  apply continuous_pi
  intro k
  change Continuous (fun x : EndCompactReal=>if k%2=0 then c (k/2) else x (k/2))
  split
  · exact continuous_const
  · exact continuous_apply _

def endCompactDecodeInput (p : EndCompactBranch×EndCompactBaire) : EndCompactBranch×EndCompactBaire :=
  (fun k=>((p.1 (2*k+1)).1,(p.1 k).2),p.2)

theorem endCompactDecodeInput_continuous : Continuous endCompactDecodeInput := by
  apply Continuous.prodMk _ continuous_snd
  refine continuous_pi fun k=>?_
  exact (continuous_fst.comp ((continuous_apply (2*k+1)).comp continuous_fst)).prodMk
    (continuous_snd.comp ((continuous_apply k).comp continuous_fst))

/-- One closed bank parameter, independent of the height and of the
closed set later being reduced.  Its first branch interleaves a tree
code and an independent real argument. -/
def endCompactUniversalQ : Set (EndCompactBranch×EndCompactBaire) :=
  {p | ∀ n,(p.1 (2*Encodable.encode (endCompactTrace (endCompactDecodeInput p) n))).1=true}

theorem endCompactUniversalQ_closed : IsClosed endCompactUniversalQ := by
  have eq : endCompactUniversalQ =
      ⋂ (n : ℕ) (k : ℕ),
      {p : EndCompactBranch×EndCompactBaire |
        Encodable.encode (endCompactTrace (endCompactDecodeInput p) n)≠k} ∪
      {p : EndCompactBranch×EndCompactBaire | (p.1 (2*k)).1=true} := by
    ext p
    simp only [endCompactUniversalQ,mem_ofPred_eq,mem_iInter]
    constructor
    · intro h n k
      by_cases hk : Encodable.encode (endCompactTrace (endCompactDecodeInput p) n)=k
      · exact Or.inr (hk ▸ h n)
      · exact Or.inl hk
    · intro h n
      exact (h n _).resolve_left (fun h=>h rfl)
  rw [eq]
  refine isClosed_iInter fun n=>isClosed_iInter fun k=>?_
  have cn : Continuous (fun p=>Encodable.encode (endCompactTrace (endCompactDecodeInput p) n)) :=
    (endCompactTraceCode_continuous n).comp endCompactDecodeInput_continuous
  have ck : Continuous (fun p : EndCompactBranch×EndCompactBaire=>(p.1 (2*k)).1) :=
    continuous_fst.comp ((continuous_apply (2*k)).comp continuous_fst)
  exact ((isClosed_discrete ({k}ᶜ : Set ℕ)).preimage cn).union
    ((isClosed_singleton (x:=true)).preimage ck)

theorem endCompact_universal_restricts_any_closed_graph
    {C : Set (EndCompactBranch×EndCompactBaire)} (hC : IsClosed C)
    (x y : EndCompactReal) (z : EndCompactBaire) :
    ((fun k=>(endCompactJoinInput (endCompactCodeClosed C) x k,y k)),z)∈endCompactUniversalQ ↔
      ((fun k=>(x k,y k)),z)∈C := by
  let c := endCompactCodeClosed C
  let p (k : ℕ) := (endCompactJoinInput c x k,y k)
  have odd : endCompactDecodeInput (p,z)=((fun k=>(x k,y k)),z) := by
    have e : (fun k=>((p (2*k+1)).1,(p k).2))=(fun k=>(x k,y k)) := by
      funext k
      exact congrArg (fun b=>(b,y k)) (congrFun (endCompact_join_odd c x) k)
    exact congrArg (fun r=>(r,z)) e
  change (∀ n,(p (2*Encodable.encode (endCompactTrace (endCompactDecodeInput (p,z)) n))).1=true) ↔ _
  rw [odd, endCompact_codeClosed_exact hC]
  exact forall_congr' (fun n=>by
    rw [show (p (2*Encodable.encode (endCompactTrace ((fun k=>(x k,y k)),z) n))).1 =
        c (Encodable.encode (endCompactTrace ((fun k=>(x k,y k)),z) n)) from
      congrFun (endCompact_join_even c x) _])

theorem endCompact_empty_code_live (y : EndCompactReal) :
    (fun k=>(false,y k))∈EndCompactLiveBranches endCompactUniversalQ := by
  rintro ⟨z,hz⟩
  have b : false=true := hz 0
  cases b

#print axioms endCompactUniversalQ_closed
#print axioms endCompact_universal_restricts_any_closed_graph
end
end InvariantsUniversality.Chapter18

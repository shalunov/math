import IU13BStageFactor

/-! Connect the internally enumerated antichain to the public analytic
failure test. Its outer real presentations are arbitrary. Every putative
failure needs a new point or label. This does not assume a collapse or
a well-founded-tree absoluteness theorem. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


def Escape (M : Z) (v : ℕ → Second) (a : Assignment) :=
  ∃ L : C → C, Respects L a ∧ ∃ t : Second,
    (∀ i, ¬ Second.Compatible L t (v i)) ∧
    ∃ x ∈ t.H, tape x ∉ M ∨ tape (L x) ∉ M

theorem failure_exact {v : ℕ → Second} {a : Assignment} {Y : Z}
    (e : range (sndCode ∘ v) = Y) (cov : Covers a Y) (s : Safe M a Y) :
    ∃ (q : ℕ → R) (r : ℕ → C), (∀ i, (q i).a = a ∧ (q i).b = v i) ∧
      (∀ i, (q i).Codes (codeEquiv.symm (r i))) ∧
      (r ∈ Predensity.failure ↔ Escape M v a) := by
  have ok (i : ℕ) : Dom a (v i) :=
    cov (v i) (e ▸ (mem_range.mpr ⟨i,rfl⟩ : sndCode (v i) ∈ range (sndCode ∘ v)))
  let q : ℕ → R := fun i => ⟨a,v i,ok i⟩
  choose d hd using fun i => (q i).exists_code
  let r := fun i => codeEquiv (d i)
  have codes (i : ℕ) : (q i).Codes (codeEquiv.symm (r i)) := by
    rw [show codeEquiv.symm (r i) = d i from codeEquiv.symm_apply_apply _]
    exact hd i
  refine ⟨q,r,fun _ => ⟨rfl,rfl⟩,codes,?_⟩
  rw [Predensity.failure_iff codes (fun _ => rfl)]
  constructor
  · rintro ⟨L,h,t,bad⟩
    refine ⟨_,h,t,bad,?_⟩
    by_contra! k
    obtain ⟨c,hc,j⟩ := s t (fun x hx => (k x hx).1) L h (fun x hx => (k x hx).2)
    rw [← e] at hc
    obtain ⟨i,u⟩ := mem_range.mp hc
    rw [← snd_inj u] at j
    exact bad i j
  · exact fun ⟨L,h,t,bad,_⟩ => ⟨L,h,t,bad⟩

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

theorem analytic_test (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (H : ModelsSeparation M)
    (sep : Separates M) (rep : Replaces M)
    (hg : Generic P K) (u : Align P K F)
    {Y : Z} (hy : Y ∈ extension P K) (anti : Anti (extension P K) F Y)
    (pred : Predense (extension P K) F Y) :
    MeasureTheory.AnalyticSet Predensity.failure ∧
    ∃ (v : ℕ → Second) (a : Assignment) (q : ℕ → R) (r : ℕ → C),
      range (sndCode ∘ v) = Y ∧ seqCode (sndCode ∘ v) ∈ M ∧ tape (serial v) ∈ M ∧
      Carries P K a ∧ Covers a Y ∧ Safe M a Y ∧
      (∀ i, (q i).a = a ∧ (q i).b = v i) ∧
      (∀ i, (q i).Codes (codeEquiv.symm (r i))) ∧
      (r ∈ Predensity.failure ↔ Escape M v a) := by
  obtain ⟨_,v,e,m,j,_,a,k,c,s,_⟩ := maximal hc ho H sep rep hg u hy anti pred
  obtain ⟨q,r,t,w,l⟩ := failure_exact e c s
  exact ⟨Predensity.failure_analytic,v,a,q,r,e,m,j,k,c,s,t,w,l⟩

end IU13B.Factor

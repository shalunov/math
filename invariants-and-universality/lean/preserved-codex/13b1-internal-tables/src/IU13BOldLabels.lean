import IU13BFailure

/-! No old finite labelled list can witness failure above a single
first condition of the chosen filter. The quantifier on labels is free
off that condition. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

def Respects (F : C → C) (a : Assignment) := ∀ x y, a.val x = some y → F x = y

def Safe (M : Z) (a : Assignment) (Y : Z) :=
  ∀ b, Allowed M b → ∀ L : C → C, Respects L a → (∀ x ∈ b.H, tape (L x) ∈ M) →
    ∃ c, sndCode c ∈ Y ∧ Agree L b c

theorem respects_of (u : Align P K F) {a : Assignment} (k : Carries P K a) :
    Respects F a := fun _ _ h => (u.value k h).2

theorem respects_change {a : Assignment} (v : Respects F a) {b : Second} (d : Dom a b) :
    ∀ x ∈ b.H, F x = a.total x := fun x h => v x _ ((⟨a,b,d⟩ : R).data h)

theorem labelled {a : Assignment} (ma : a ∈ (stock A B U V).A) (v : Respects F a)
    (H : Finset C) (m : ∀ x ∈ H, tape x ∈ M) (n : ∀ x ∈ H, tape (F x) ∈ M) :
    ∃ q ∈ (stock A B U V).A, q.Ext a ∧ Respects F q ∧ ∀ x ∈ H, q.val x ≠ none := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨_,ma,First.ext_id _,v,by simp⟩
  | @insert x H _ ih =>
    obtain ⟨q,l,e,w,d⟩ := ih (fun y h => m _ (Finset.mem_insert_of_mem h))
      (fun y h => n _ (Finset.mem_insert_of_mem h))
    by_cases k : q.val x = none
    · have p := q.put_ext x (F x) k
      refine ⟨_,put_mem l (m _ (Finset.mem_insert_self _ _)) (n _ (Finset.mem_insert_self _ _)) k,
        fun _ _ h => p.1 _ _ (e _ _ h),?_,?_⟩
      · intro z y h
        by_cases t : z = x
        · subst z
          exact Option.some.inj (p.2.symm.trans h)
        · exact w _ _ (by simpa [Assignment.put,t] using h)
      · intro y h
        rcases Finset.mem_insert.mp h with rfl|r
        · rw [p.2]; simp
        · exact stronger p.1 (d _ r)
    · exact ⟨_,l,e,w,fun y h => (Finset.mem_insert.mp h).elim (fun r => r.symm ▸ k) (d y)⟩

theorem safe_of {a : Assignment} (ma : a ∈ (stock A B U V).A)
    {Y : Z} (cov : Covers a Y)
    (h : ∀ q ∈ (stock A B U V).A, q.Ext a → ¬ Fails q Y) :
    Safe M a Y := by
  intro b l L r n
  obtain ⟨q,m,e,w,d⟩ := labelled ma r b.H l n
  have u : Covers q Y := fun c k x f => stronger e (cov c k x f)
  by_contra k
  refine h _ m e ⟨u,b,d,fun c hc t => ?_⟩
  obtain ⟨s,x,y⟩ := t
  exact k ⟨_,hc,s,x.change (fun z a => (respects_change w (b := b) d z a).symm),
    y.change (fun z a => (respects_change w (b := c) (u c hc) z a).symm)⟩

theorem nonfailure (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M)
    (hg : Generic P K) (u : Align P K F)
    {Y : Z} (hy : Y ∈ M) (sub : Y ⊆ seconds (extension P K))
    (pred : Predense (extension P K) F Y) {b : Assignment}
    (k : Carries P K b) (cov : Covers b Y) :
    ∃ a, Carries P K a ∧ a.Ext b ∧ Covers a Y ∧ Safe M a Y := by
  obtain ⟨D,hd,h⟩ := failures hc ho sep hy sub
  obtain ⟨p,hp,t⟩ := decide_set B sep hg hd
  obtain ⟨r,kr,er⟩ := extract A hp
  rcases t with hit|avoid
  · rw [← er] at hit
    obtain ⟨cover,c,d,no⟩ := (h r kr.choose).mp hit
    have l := legal_of B hg u (p := ⟨r,c,d⟩) kr
    obtain ⟨z,hz,s,_,x,y⟩ := pred c l
    have v := respects_of u kr
    exact (no _ hz ⟨s,x.change (respects_change v (b := c) d),
      y.change (respects_change v (b := z) (cover z hz))⟩).elim
  obtain ⟨a,ka,x,y⟩ := combine A hg k kr
  have w : Covers a Y := fun c l z f => stronger x (cov c l z f)
  have ma : a ∈ (stock A B U V).A := ka.choose
  refine ⟨_,ka,x,w,safe_of ma w ?_⟩
  intro q m e v
  have l : graph r ⊆ graph q := graph_ext.mpr (fun _ _ j => e _ _ (y _ _ j))
  rw [er] at l
  exact avoid ⟨graph q,m⟩ ((A.order _ _).mpr l) ((h _ m).mpr v)

end IU13B.Factor

import IU844Lottery

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ D T n k S A B E a b x y μ ρ V K H j s ε : M}
set_option maxHeartbeats 12000000

theorem SigmaAlgebra.union (h : SigmaAlgebra w c E) (zf : ZF M) (hw : Omega w)
    (ha : A ∈ᵐ E) (hb : B ∈ᵐ E) : ∃ U, Union A B U ∧ U ∈ᵐ E := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨o,so,ho⟩ := hw.1.2 z hz
  let R := fun i u => (i = z ∧ u = A) ∨ (¬ i = z ∧ u = B)
  have dR : Internal₂ R := by
    intro α i u hi hu
    unfold R
    inside
  have tt : ∀ i, i ∈ᵐ w → ∃! u, R i u := by
    intro i _
    by_cases h : i = z
    · exact ⟨A,.inl ⟨h,rfl⟩,fun _ r => r.elim And.right (fun k => absurd h k.1)⟩
    · exact ⟨B,.inr ⟨h,rfl⟩,fun _ r => r.elim (fun k => absurd k.1 h) And.right⟩
  obtain ⟨f,hf,r⟩ := zf.graphOf R w dR tt
  have mf : Maps f w E := by
    refine ⟨hf,?_⟩
    intro i U _ app
    rcases ((r i U).1 app).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ha
    · exact hb
  obtain ⟨U,hu,he⟩ := h.2.2.2 f mf
  have oz : ¬ o = z := fun e => zf.not_mem_self _ (e ▸ so.mem)
  refine ⟨U,fun t => (hu t).trans ⟨?_,?_⟩,he⟩
  · rintro ⟨i,V,_,app,ht⟩
    rcases ((r i V).1 app).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl ht
    · exact .inr ht
  · exact fun p => p.elim (fun k => ⟨z,A,hz,(r z A).2 ⟨hz,.inl ⟨rfl,rfl⟩⟩,k⟩)
      (fun k => ⟨o,B,ho,(r o B).2 ⟨ho,.inr ⟨oz,rfl⟩⟩,k⟩)

theorem SigmaAlgebra.diff (h : SigmaAlgebra w c E) (zf : ZF M) (hw : Omega w)
    (ha : A ∈ᵐ E) (hb : B ∈ᵐ E) : ∃ U, Diff A B U ∧ U ∈ᵐ E := by
  obtain ⟨C,hc,ce⟩ := h.2.2.1 A ha
  obtain ⟨P,hp,pe⟩ := h.union zf hw ce hb
  obtain ⟨U,hu,ue⟩ := h.2.2.1 P pe
  refine ⟨U,fun t => ?_,ue⟩
  rw [hu t,hp t,hc t]
  constructor
  · rintro ⟨tc,hp'⟩
    exact ⟨Classical.byContradiction (fun n => hp' (.inl ⟨tc,n⟩)),fun k => hp' (.inr k)⟩
  · rintro ⟨ta,nb⟩
    exact ⟨h.2.1 A ha t ta,fun k => k.elim (fun l => l.2 ta) nb⟩

theorem FiniteLaw.mono (law : FiniteLaw w c E μ) (zf : ZF M) (hw : Omega w)
    (sub : Sub A B) (ha : App μ A a) (hb : App μ B b) : Sub a b := by
  have ad := law.2.1.domain ha
  have bd := law.2.1.domain hb
  obtain ⟨U,hu,ud⟩ := law.1.diff zf hw bd ad
  have dis : Disj A U := fun i ai ui => ((hu i).1 ui).2 ai
  have un : Union A U B := by
    intro i
    rw [hu i]
    by_cases h : i ∈ᵐ A
    · exact iff_of_true (sub i h) (.inl h)
    · simp only [h,not_false_eq_true,and_true,false_or]
  obtain ⟨u,au⟩ := law.2.1.total ud
  have plus := law.2.2.2.2.1 A U B a u b ad ud dis un ha au hb
  exact fun i hi => (plus i).2 (.inl hi)

theorem RSum.mono_left (ha : RSum w a ε x) (hb : RSum w b ε y) (h : Sub a b) : Sub x y := by
  intro i hi
  apply (hb i).2
  rcases (ha i).1 hi with g|g|⟨u,v,t,au,ve,r⟩
  · exact .inl (h i g)
  · exact .inr (.inl g)
  · exact .inr (.inr ⟨u,v,t,h u au,ve,r⟩)

def Elicit (w D T S n s k V : M) : Prop :=
  ∃ i j t l, App D n i ∧ Succ i j ∧ Maps t j w ∧ PrefixEq t s i ∧
    App t i k ∧ App S t l ∧ Decode T n k l V

def Possible (w D T S n s V : M) : Prop :=
  ∃ k, k ∈ᵐ w ∧ Elicit w D T S n s k V

def Price (w c D T S n s ε ρ : M) : Prop :=
  BorelProbability w c ρ ∧ ∀ V, Clopen w c V → ¬ Possible w D T S n s V →
    ∃ x v o, App ρ V x ∧ RSum w x ε v ∧ UnitMass w o ∧ Sub v o

theorem Price.produce (pr : Price w c D T S n s ε ρ) (zf : ZF M) (hw : Omega w)
    (charge : AboveThreshold w ρ K ε) (cl : Clopen w c V) (inc : Sub K V) :
    Possible w D T S n s V := by
  by_contra no
  obtain ⟨a,b,o,ha,hb,ho,_,large⟩ := charge
  obtain ⟨x,v,p,hx,hv,hp,le⟩ := pr.2 V cl no
  obtain ⟨E,_,law⟩ := pr.1.1
  have op : o = p := zf.ext o p fun r => (ho r).trans (hp r).symm
  subst p
  exact large ((hb.mono_left hv (law.mono zf hw inc ha hx)).trans le)

def Protects (w c D T S n s K : M) : Prop :=
  ∀ j V, j ∈ᵐ w → Hull c K j V → Possible w D T S n s V

theorem Price.protect (pr : Price w c D T S n s ε ρ) (zf : ZF M) (hw : Omega w)
    (avoid : CompactAvoidance w c Y q) (ht : FullProbability w Y τ)
    (pureLaw : ¬ HasPart w c Y q τ) (ep : Positive w ε) :
    ∃ K, Compact w c K ∧ Small q τ K ∧ Protects w c D T S n s K := by
  obtain ⟨K,ck,ak,nk⟩ := avoid τ ht pureLaw ρ pr.1 ε ep
  refine ⟨K,ck,nk,?_⟩
  intro j V hj hu
  obtain ⟨cl,inc⟩ := hu.neighborhood zf ck.1 hj
  exact pr.produce zf hw ak cl inc

/-- Direct use of the neutral clause at the same model and carrier. -/
theorem protect_of_clause (clause : Clause842.{u}) (zf : ZF M) (hw : Omega w) (ad : AD w)
    (hc : Cantor w c) (hq : CountableQuotient w c Y q)
    (ht : FullProbability w Y τ) (pureLaw : ¬ HasPart w c Y q τ)
    (ep : Positive w ε) (pr : Price w c D T S n s ε ρ) :
    ∃ K, Compact w c K ∧ Small q τ K ∧ Protects w c D T S n s K :=
  pr.protect zf hw (clause M zf w hw ad c hc Y q hq) ht pureLaw ep

end IU844

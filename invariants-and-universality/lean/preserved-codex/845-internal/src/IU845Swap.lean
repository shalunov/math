import IU845Threshold
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z o Y q μ ρ K F t H U τ : M}

theorem Cover.eventMono (h : Cover w C z μ ρ K F) (Z : ZF M)
    (s : Scope w C μ z o Y q) {i j : M} (jw : j ∈ₘ w) (ij : i ∈ₘ j)
    (ev : Event C z μ F i t) : Event C z μ F j t := by
  let b : Base M := ⟨Z,w,s.1⟩
  let l : N b := ⟨i,Z.transOmega s.1 j jw i ij⟩
  let k : N b := ⟨j,jw⟩
  have hz := s.2.2.2.1
  obtain ⟨tc,p,tp,m⟩ := ev
  obtain ⟨r,tr⟩ := thresholdEx k hz
  refine ⟨tc,r,tr,?_⟩
  intro n g ng
  obtain ⟨_,_,v⟩ := (h.1.pair ng).2
  obtain ⟨B,a,ba,_,e⟩ := v.vertical Z s tc
  have good : Good b a := (s.2.2.2.2.2.1.1.1.1.pair ba).2
  have pa := (e p).mpr (m n g ng)
  exact (e r).mp ((good.iff (tr.code k hz)).mpr
    (good.down ((good.iff (tp.code l hz)).mp pa) (thresholdAnti (show l < k from ij).le)))

theorem Cover.sectionInter (h : Cover w C z μ ρ K F) (Z : ZF M)
    (s : Scope w C μ z o Y q) (tc : t ∈ₘ C) :
    ∃ B v, At μ B v ∧ (∀ r, r ∈ₘ C → At K r t → r ∈ₘ B) ∧
      ∀ p, p ∈ₘ v → Persistent C μ F p t := by
  have law := s.2.2.2.2.2.1.1.1
  let P (i r : M) := r ∈ₘ C ∧ ∀ g, At F i g → Appears g r t
  have d : D (fun u : Fin 2 → M => P (u 0) (u 1)) := by
    unfold P Appears
    by_formula
  have ex : ∀ n, n ∈ₘ w → ∃ B, Borel w C B ∧ ∀ r, r ∈ₘ B ↔ P n r := by
    intro n nw
    obtain ⟨g,ng⟩ := h.1.get nw
    obtain ⟨_,_,v⟩ := (h.1.pair ng).2
    obtain ⟨B,_,ba,e,_⟩ := v.vertical Z s tc
    exact ⟨B,(law.1.pair ba).1,fun r => (e r).trans (and_congr_right fun _ =>
      ⟨fun k _ nd => h.1.uniq ng nd ▸ k,fun k => k g ng⟩)⟩
  obtain ⟨B,bb,e⟩ := Z.borelAll s.1 C P d ex
  obtain ⟨v,bv⟩ := law.1.get bb
  refine ⟨B,v,bv,?_,?_⟩
  · intro r rc kt
    exact (e r).mpr ⟨rc,fun i _ => ⟨rc,fun g ig => h.2.1 i g ig r t rc tc kt⟩⟩
  · intro p pv n g ng
    obtain ⟨_,_,m⟩ := (h.1.pair ng).2
    obtain ⟨D,u,du,eq,found⟩ := m.vertical Z s tc
    apply (found p).mp
    apply law.mono Z s.1 bv du _ p pv
    intro r rb
    obtain ⟨rc,k⟩ := (e r).mp rb
    exact (eq r).mpr ⟨rc,(k n (h.1.pair ng).1).2 g ng⟩

set_option maxHeartbeats 1000000 in
/-- Completed null-section control for any set contained in a product
cover of vanishing cost. The exceptional set is one internal Borel set. -/
theorem Cover.swap (h : Cover w C z μ ρ K F) (Z : ZF M)
    (s : Scope w C μ z o Y q) (law : FiniteLaw w ρ (Borel w C)) :
    Null w C ρ z (fun t => ¬ Null w C μ z (fun r => At K r t)) := by
  have d : D (fun v : Fin 2 → M => Event C z μ F (v 0) (v 1)) := by
    unfold Event Threshold Persistent Found High Succ
    by_formula
  obtain ⟨f,g,e⟩ := Z.setSequence w (Event C z μ F) (Borel w C) d (by
    intro i iw
    obtain ⟨B,bz,t⟩ := h.eventNull Z s law iw
    exact ⟨B,(law.1.pair bz).1,t⟩)
  obtain ⟨A,ba,un⟩ := BorelSequence.union g Z
  obtain ⟨v,av⟩ := law.1.get ba
  have inc : ∀ i j D B, i ∈ₘ j → At f i D → At f j B → Sub D B := by
    intro i j D B ij id' jb r rd
    exact (e j B jb r).mpr (h.eventMono Z s (g.pair jb).1 ij ((e i D id' r).mp rd))
  have hz := s.2.2.2.1
  have ev : EmptySet v := by
    intro p pv
    obtain ⟨i,B,u,ib,bu,pu⟩ := increasing_test Z s law g inc un av pv
    obtain ⟨D,dz,hd⟩ := h.eventNull Z s law (g.pair ib).1
    rw [Z.ext D B fun t => (hd t).trans (e i B ib t).symm] at dz
    exact hz p (law.1.uniq bu dz ▸ pu)
  refine ⟨A,ba,Z.emptyEq ev hz ▸ av,?_⟩
  intro t tc bad
  obtain ⟨B,u,bu,covers,persist⟩ := h.sectionInter Z s tc
  let b : Base M := ⟨Z,w,s.1⟩
  have cu := (s.2.2.2.2.2.1.1.1.1.pair bu).2
  have ne : ¬ EmptySet u := fun empty =>
    bad ⟨B,(s.2.2.2.2.2.1.1.1.1.pair bu).1,Z.emptyEq empty hz ▸ bu,covers⟩
  have gu : Good b u := cu
  obtain ⟨x,xu,xp⟩ := gu.some ne
  obtain ⟨i,ix⟩ := thresholdSmall xp
  obtain ⟨p,tp⟩ := thresholdEx i hz
  obtain ⟨S,is'⟩ := g.get i.mem
  exact (un t).mpr ⟨_,S,is',(e _ S is' t).mpr
    ⟨tc,p,tp,persist p (gu.mem (tp.code i hz) xu ix)⟩⟩

/-- The unresolved local existence of a product majorant is recorded
separately. It concerns only the specific representative error graph. -/
def ErrorCoverGoal (M : Type u) [L.Structure M] : Prop :=
  ZF M → ∀ w C coin z o Y q U τ ρ H K : M, Scope w C coin z o Y q →
    UF Y U → Indicator z o Y U τ → Represents w C Y q ρ τ → At ρ C o →
    Relation C Y H → Relation C C K →
    (∀ r t y, r ∈ₘ C → At q t y → (At K r t ↔ Err Y U H r y)) →
    (∀ r, r ∈ₘ C → Null w C ρ z (fun t => At K r t)) →
    ∃ F, Cover w C z coin ρ K F

theorem covered_error (Z : ZF M) (s : Scope w C μ z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represents w C Y q ρ τ)
    (link : ∀ r t y, r ∈ₘ C → At q t y → (At K r t ↔ Err Y U H r y))
    (h : Cover w C z μ ρ K F) :
    ∃ G, G ∈ₘ U ∧ ∀ y, y ∈ₘ G → Null w C μ z (fun r => Err Y U H r y) :=
  descend_exception Z s hu ind rep link (h.swap Z s rep.1)

end IU845

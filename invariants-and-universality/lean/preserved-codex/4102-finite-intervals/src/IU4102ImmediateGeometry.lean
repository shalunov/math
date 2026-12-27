import IU4102ImmediateIntervals
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Only genuinely longer intervals remain in the geometric input. For
the upper half, lengths equal to the endpoint are also discharged. -/
def LongerUpper (a X R C E : V) : Prop :=
  ∀ u v d, u ∈ v → le v a → tail u v d → ¬ succ u v → d ≠ v →
    RelativeCoding X R C E u v d

def LongerLower (a X R C E : V) : Prop :=
  ∀ u v d, u ∈ v → le v a → tail u v d → ¬ succ u v →
    RelativePlacing X R C E u v d

theorem FixedDiagram.geometryFromLonger (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (up : LongerUpper a X R C E) (lo : LongerLower a X R C E) :
    ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a := by
  have lower (u v d : V) (uv : u ∈ v) (va : le v a) (td : tail u v d) :
      RelativePlacing X R C E u v d := by
    by_cases s : succ u v
    · exact h.oneStepPlacement H hw ha lad tw s va td
    · exact lo u v d uv va td s
  obtain ⟨z,_,zz⟩ := hw.1.1
  have za := emptyBelow H zz ha pa
  obtain ⟨_,b,p,S,bij,bp,pres,base⟩ := h.presentFromZeroPlacement H ha pa lad tw zz
    (lower z a a za (.inr rfl) (baseTail H zz a ha))
  refine ⟨b,p,S,bij,bp,pres,base.withForward ?_,?_⟩
  · intro u v d ou ov ua va nv td
    have uv : u ∈ v := by
      rcases compareOrd H ou ov with (uv|rfl)|vu
      · exact uv
      · exact (nv (fun _ h => h)).elim
      · exact (nv (ou.1 v vu)).elim
    have lv := leOfSub H ov ha va
    apply h.transportForward H ha base pres (leOfSub H ou ha ua) lv
    apply h.upperFromCoding H ha lad tw uv lv td
    intro ne
    by_cases sv : succ u v
    · exact h.oneStepCoding H hw ad ha cnt lad tw sv lv td
    · exact up u v d uv lv td sv ne
  · intro u v d uv va td
    rcases uv with uv|rfl
    · exact h.transportAttainment H ha base pres (.inl (subOfLe ha va u uv)) va
        (rowSet tw.2.2.1 (.inr rfl))
        (h.attainFromPlacement H ha lad tw uv va td (lower u v d uv va td))
    · obtain ⟨x,ax⟩ := total h.defaults (show le a a from .inr rfl)
      obtain ⟨g,gg,_,_,_⟩ := quotientMap H tw lad ha (.inr rfl) pa
      obtain ⟨t,xt⟩ := total gg (h.codes a x ax)
      exact diagonalAttainment H ha tw base va ⟨t,(typed gg xt).2⟩ td

/-- No relative interval hypotheses here. This is a single-model existence
result, for all heights, including both bounds on every immediate interval. -/
theorem actualImmediateGeometry (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O z U J N F₀ F₁ F₂ f D₀ J₀,
      ladder w a L ∧ tower w a L C E Q ∧ z ∈ w ∧ void z ∧
      (∀ i n r, rel L i n r → TripleRank w a z r) ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      OccurrenceRun w a L C E W P A G K M X z U J N F₀ F₁ F₂ f ∧
      D₀ ∈ X ∧ val B D₀ J₀ ∧ (∀ i g, val J₀ i g → DistinctNodes E i g) ∧
      ∀ i j d, succ i j → le j a → tail i j d →
        (∀ D, cls (el X) (meet R i) D → emb (cls (el D) (meet R j)) (row Q d)) ∧
        ∃ D, cls (el X) (meet R i) D ∧ emb (row Q d) (cls (el D) (meet R j)) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,lad,tw,zw,zz,tr,h⟩ :=
    fixedDiagramExists H hw ad ha cnt
  obtain ⟨U,J,N,F₀,F₁,F₂,f,run⟩ := actualOccurrenceRun H hw ha ad lad tw h.toFixedBank zw zz tr
  obtain ⟨D₀,J₀,dx,dj,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  exact ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,U,J,N,F₀,F₁,F₂,f,D₀,J₀,lad,tw,zw,zz,tr,h,run,
    dx,dj,good,h.immediateIntervals H hw ad ha cnt lad tw⟩

/-- Conditional assembly only. All three open inputs concern one and
the same physical space. No hypotheses are put on the target tower,
the rule set, the observer or the equivalence relations. -/
theorem FixedDiagram.conditionalTransfer (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (up : LongerUpper a X R C E) (lo : LongerLower a X R C E)
    (canon : Simultaneous w X O R a) :
    (∃ L', ladder w a L') ∧
    ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
      ∀ C' E' Q', tower w a L' C' E' Q' →
        ∀ θ rules' U, ord θ → rules rules' θ → sub U θ → bounds Q' a θ rules' U := by
  obtain ⟨_,_,_,_,_,pres,geo,att⟩ := h.geometryFromLonger H hw ad ha pa cnt lad tw up lo
  refine ⟨⟨L,lad⟩,?_⟩
  intro L' lad'
  refine ⟨towerExists H hw ha lad',?_⟩
  intro C' E' Q' tw' θ rules' U oθ hr hu
  exact boundsOnAnyLadder H hw ha lad lad' tw tw' cnt geo att pres canon oθ hr hu

end IU4102.Native

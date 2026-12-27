import IU4102PairSpaces
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

theorem SharedIndex.sameParent {s t : Prop}
    (left : SharedLabels w a L W i c₀ s) (right : SharedLabels w a L W i c₁ t)
    (h : SharedIndex c₀ c₁ m n) : Siblings w a L W i m n := by
  obtain ⟨r,rm,rn⟩ := h
  exact (left.parent r m rm).symm.trans (right.parent r n rn)

theorem MemberPair.sameParent {s t v' u' : Prop}
    (left : ClassLabels w a L W i p₀ s) (right : ClassLabels w a L W i p₁ t)
    (lc : SharedLabels w a L W i q₀ u') (rc : SharedLabels w a L W i q₁ v')
    (h : MemberPair p₀ p₁ q₀ q₁ m n) : Siblings w a L W i m n := by
  obtain ⟨r,b,mr,nb,rb⟩ := h
  exact (left.parent m r mr).trans ((rb.sameParent lc rc).trans (right.parent n b nb).symm)

theorem RawBelow.symm (r : RawBelow D D' k) : RawBelow D' D k :=
  fun i ik f => (r i ik f).symm

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.commonRead (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k) :
    RawBelow J J' k := by
  have h := dgm.bank
  exact actualRawPrefixLocality H dgm.nats dgm.height dgm.ladders dgm.rows h.layout
    dgm.lraw (.inl ka) h.defaults h.codes h.first h.second h.tags h.lifts h.reads
    dgm.leval dgm.swap.leval r

theorem ReadDiagrams.diagonal (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k)
    (ik : i ∈ k) (mw : m ∈ w) : SameNode E J J' i m m := by
  have ia := dgm.height.1 k ka i ik
  obtain ⟨f,jf⟩ := total dgm.leval.1 ia
  obtain ⟨x,mx⟩ := total (dgm.bank.typedAt dgm.left jf) mw
  exact ⟨f,f,x,x,jf,(dgm.commonRead H ka r i ik f).mp jf,mx,mx,
    (towerEquiv H dgm.rows dgm.ladders dgm.height (.inl ia)).1 x
      (typed (dgm.bank.typedAt dgm.left jf) mx).2⟩

theorem ReadDiagrams.rigid (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k)
    (s : SimplePrefix E J k) (ik : i ∈ k) (mn : SameNode E J J' i m n) : m = n := by
  obtain ⟨f,g,x,y,jf,jg,mx,ny,e⟩ := mn
  have eq := unique dgm.leval.1 ((dgm.commonRead H ka r i ik g).mpr jg) jf
  subst g
  exact s i ik f jf m n x y mx ny e

theorem ReadDiagrams.commonPrefix (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ka : k ∈ a) (r : RawBelow D D' k) : meet R k D D' := by
  intro i ik
  exact (dgm.cuts data (dgm.height.1 k ka i ik)).mpr
    ⟨fun m mw => ⟨m,dgm.diagonal H ka r ik mw⟩,
      fun m mw => ⟨m,dgm.swap.diagonal H ka r.symm ik mw⟩⟩

theorem ReadDiagrams.commonParents (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k)
    (jk : succ j k) (siblings : Siblings w a L W k m n) :
    ParentMeets w a L W E J J' k m n := by
  by_cases h : ∃ i l, PhysicalParent w a L W k m i l
  · obtain ⟨i,l,ml⟩ := h
    obtain ⟨p,kp⟩ := total dgm.bank.layout.parents (show k ∈ a ∧ ∃ j, succ j k from ⟨ka,j,jk⟩)
    have ty := (dgm.bank.layout.plan k j p kp jk).typed m i l
      ((dgm.bank.parents k p m i l kp).mpr ml)
    exact .inr ⟨i,l,l,ml,(siblings i l).mp ml,dgm.diagonal H ka r ((jk i).mpr ty.2.1) ty.2.2⟩
  exact .inl ⟨h,fun ⟨i,l,nl⟩ => h ⟨i,l,(siblings i l).mpr nl⟩⟩


end IU4102.Native

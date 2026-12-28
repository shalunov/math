import IU4102RestrictedClasses
import IU4102PreparedExtraLabels

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r : N M} {U U' Y Z b y w : M.obj}

variable {j f f' : M.obj}

/-- Both actual moved diagrams, all native pair labels, and the
correspondence of class incidence with the original record restrictions. -/
structure RestrictedPair (s : Setting M) (h : Batch M)
    (d t k i j U U' Y Z c c' p p' q q' f f' : M.obj) : Prop where
  split : AlignedSplit s h d t k U U' Y Z c c'
  classes : AlignedClasses s h d t k i U U' p p' q q'
  left : PairSide M.omega s.P.a s.L s.W k i j c p q f
    (Private (bookOf s h) d t k) (LocalOnly s h d t k i)
  right : PairSide M.omega s.P.a s.L s.W k i j c' p' q' f'
    (Private (bookOf s h) t d k) (LocalOnly s h t d k i)
  typed : TypedPair k i j c c' p p' q q' f f' Y Z
  extraLeft : ¬ Private (bookOf s h) d t k → ∀ (m n : N M) (b y : M.obj),
    IU4102.rel U j m.v b → IU4102.rel U j n.v y →
    (InGroup f b y ↔ Restricted s (extraAlphabet s h d t k i) d d i j m n)
  extraRight : ¬ Private (bookOf s h) t d k → ∀ (m n : N M) (b y : M.obj),
    IU4102.rel U' j m.v b → IU4102.rel U' j n.v y →
    (InGroup f' b y ↔ Restricted s (extraAlphabet s h t d k i) t t i j m n)

theorem AlignedSplit.restrictedPair (act : Actual s h D₀) (ad : IU4102.AD M.omega)
    (a : AlignedSplit s h d t k U U' Y Z c c') (ki : IU4102.succ k i) (ij : IU4102.succ i j) :
    ∃ p p' q q' f f', RestrictedPair s h d t k i j U U' Y Z c c' p p' q q' f f' := by
  obtain ⟨p,p',q,q',g⟩ := a.restrictedLabels s h act ad ki
  have ar := a.reversed s h
  have gr := g.reversed s h
  obtain ⟨f,lf,bits,exactL⟩ := extra_labels s h act ad a.prior ki ij a.left g.left.labels
    (q:=q) (fun _ _ m _ mb => (g.common_iff s h a (m:=m) mb).mp)
  obtain ⟨f',lf',bits',exactR⟩ := extra_labels s h act ad ar.prior ki ij ar.left gr.left.labels
    (q:=q') (fun _ _ m _ mb => (gr.common_iff s h ar (m:=m) mb).mp)
  exact ⟨p,p',q,q',f,f',a,g,⟨a.first,g.left,g.sharedLeft,lf⟩,
    ⟨a.second,g.right,g.sharedRight,lf'⟩,
    ⟨a.below,a.data,g.classBits s h act a ki,gr.classBits s h act ar ki,
      g.crossBits s h act a ki,bits,bits'⟩,
    fun no m n b y mb => exactL (a.left.per.types mb).1 no m n b y mb,
    fun no m n b y mb => exactR (a.right.per.types mb).1 no m n b y mb⟩

theorem RestrictedPair.privateRight (g : RestrictedPair s h d t k i j U U' Y Z c c' p p' q q' f f')
    (priv : Private (bookOf s h) t d k) :
    PairSide M.omega s.P.a s.L s.W k i j c' p' q' f' True (LocalOnly s h t d k i) := by
  have right := g.right
  rw [eq_true priv] at right
  exact right

theorem AlignedSplit.typedPrivateRight (act : Actual s h D₀) (ad : IU4102.AD M.omega)
    (a : AlignedSplit s h d t k U U' Y Z c c') (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (priv : Private (bookOf s h) t d k) :
    ∃ p p' q q' f f',
      PairSide M.omega s.P.a s.L s.W k i j c p q f
        (Private (bookOf s h) d t k) (LocalOnly s h d t k i) ∧
      PairSide M.omega s.P.a s.L s.W k i j c' p' q' f' True (LocalOnly s h t d k i) ∧
      TypedPair k i j c c' p p' q q' f f' Y Z ∧
      RestrictedPair s h d t k i j U U' Y Z c c' p p' q q' f f' := by
  obtain ⟨p,p',q,q',f,f',g⟩ := a.restrictedPair s h act ad ki ij
  exact ⟨p,p',q,q',f,f',g.left,g.privateRight s h priv,g.typed,g⟩

#print axioms AlignedSplit.restrictedPair
#print axioms RestrictedPair.privateRight
#print axioms AlignedSplit.typedPrivateRight
end IU4102PreparedSplit

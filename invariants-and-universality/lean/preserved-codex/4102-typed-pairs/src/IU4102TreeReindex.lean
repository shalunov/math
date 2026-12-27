import IU4102TreeAlignment
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def CoversSlots (w E J J' i : V) : Prop :=
  ∀ k, k ∈ w → ∃ l, SameNode E J J' i k l

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.hits (jf : val J i f) (jg : val J' i g) :
    hit E i f g ↔ CoversSlots w E J J' i := by
  constructor
  · intro hit' k kw
    obtain ⟨x,kx⟩ := total (dgm.bank.typedAt dgm.left jf) kw
    obtain ⟨l,y,ly,e⟩ := hit' k x kx
    exact ⟨l,f,g,x,y,jf,jg,kx,ly,e⟩
  · intro cov k x kx
    obtain ⟨l,node⟩ := cov k (typed (dgm.bank.typedAt dgm.left jf) kx).1
    obtain ⟨y,ly⟩ := total (dgm.bank.typedAt dgm.right jg) (dgm.extent node).2.2
    exact ⟨l,y,ly,(dgm.readNode jf jg kx ly).mp node⟩

theorem ReadDiagrams.covers (ia : i ∈ a) :
    IncludedAt B E i D D' ↔ CoversSlots w E J J' i := by
  obtain ⟨f,jf⟩ := total dgm.leval.1 ia
  obtain ⟨g,jg⟩ := total dgm.swap.leval.1 ia
  exact (dgm.bank.includedRead dgm.left dgm.right jf jg).trans (dgm.hits jf jg)

theorem ReadDiagrams.cuts (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (ia : i ∈ a) :
    rel R i D D' ↔ CoversSlots w E J J' i ∧ CoversSlots w E J' J i := by
  obtain ⟨f,jf⟩ := total dgm.leval.1 ia
  obtain ⟨g,jg⟩ := total dgm.swap.leval.1 ia
  exact (data.cutRead ia dgm.left dgm.right jf jg).trans
    (and_congr (dgm.hits jf jg) (dgm.swap.hits jg jf))

theorem ReadDiagrams.movedPrefix (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (per : TreeAction w a L W U) (move : MovedDiagram w a L W U D D') :
    meet R a D D' := by
  intro i ia
  apply (dgm.cuts data ia).mpr
  constructor
  · intro k kw
    obtain ⟨l,kl⟩ := per.defined ia kw
    exact ⟨l,dgm.allAligned H per move kl⟩
  · intro l lw
    obtain ⟨k,kl⟩ := per.ontoAt ia lw
    exact ⟨k,dgm.symm H (dgm.allAligned H per move kl)⟩

omit dgm in
theorem FixedDiagram.reindex (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (per : TreeAction w a L W U) :
    ∃ r, graph r (el X) (el X) ∧ inj r ∧ onto r (el X) ∧
      (∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U x y) ∧
      ∀ x y, val r x y → meet R a x y := by
  obtain ⟨r,gr,ir,sr,read⟩ := per.fullRange H ⟨hw,ha,lad,data.spaced,data.words⟩ data.raw
  refine ⟨r,gr,ir,sr,read,?_⟩
  intro x y xy
  obtain ⟨J,xj⟩ := total data.family (typed gr xy).1
  obtain ⟨J',yj⟩ := total data.family (typed gr xy).2
  have ds : ReadDiagrams w a L W P A G K M C E Q X B x y J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,xj,yj⟩
  exact ds.movedPrefix H data per ((read x y).mp xy).2


end IU4102.Native

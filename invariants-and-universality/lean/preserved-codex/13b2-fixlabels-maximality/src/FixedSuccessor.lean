import FixedEvaluation
/-! The two first-coordinate conditions from the maximal-antichain
paragraph. All coding data are chosen in the original ground. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {A : Stock V} {p N π f d : V.obj}

def FixedStep (g : Generic (first V) G) (A : Stock V) (N π f d p : V.obj)
    (U L : (Ext g).obj) :=
  ∃ r D R a₀ I X K a₁,
    Original g A π f d r D R U L ∧
    a₀ ∈ G ∧ Refines (first V) a₀ p ∧ Decision A N d r D R a₀ ∧
    a₁ ∈ G ∧ Refines (first V) a₁ a₀ ∧ Refines (first V) a₁ p ∧
    Settled A N d r D R I X K a₁ ∧
    Evaluates g A N π f d r I X K U L ∧
    (∀ i s H x, V.mem i V.omega → V.atPair R i (V.ordered s H) → V.mem x H →
      V.atPair a₁ x (V.app K x) ∧ ForcesValue V a₁ x (V.app K x) ∧
      (Ext g).app (F g) ((emb g).j x) = (emb g).j (V.app K x)) ∧
    ∀ b, Refines (first V) b a₁ →
      Settled A N d r D R I X K b ∧
      ∀ (G' : Set V.obj) (g' : Generic (first V) G'), b ∈ G' →
        Evaluates g' A N π f d r I X K ((emb g').j D) ((emb g').j R)

theorem fixed_for_given (A : Stock V) (name : EdgeName A N) (book : Book V A.Q π f)
    (decoder : Decoder V A.Q π f d) (g : Generic (first V) G) (hp : p ∈ G)
    {U L : (Ext g).obj} (m : MaxByInclusion (refresh A g) (g.name N) U)
    (l : Roster (Ext g) U L) : FixedStep g A N π f d p U L := by
  obtain ⟨r,D,R,a₀,o,h₀,u,w⟩ := first_decision A name book decoder g hp m l
  obtain ⟨I,X,K,a₁,h₁,v,k⟩ := settle g h₀ o.toStored w
  have e := k.evaluate name book decoder o.toStored g h₁
  rw [o.set_image,o.rows_image] at e
  refine ⟨r,D,R,a₀,I,X,K,a₁,o,h₀,u,w,h₁,v,v.trans u,k,e,?_,?_⟩
  · intro i s H x hi row hx
    obtain ⟨_,b,c,_⟩ := k.forces_labels hi row hx
    exact ⟨b,c,f_at g h₁ b⟩
  · intro b t
    have j := k.mono t
    exact ⟨j,fun _ g' hb => j.evaluate name book decoder o.toStored g' hb⟩

theorem maximality_and_labels (A : Stock V) (name : EdgeName A N) :
    ∃ π f d, Book V A.Q π f ∧ Decoder V A.Q π f d ∧
    ∀ (G : Set V.obj) (g : Generic (first V) G) (p : V.obj), p ∈ G →
    ∀ U : (Ext g).obj, MaxByInclusion (refresh A g) (g.name N) U →
      (∃ L, Roster (Ext g) U L) ∧
      ∀ L, Roster (Ext g) U L → FixedStep g A N π f d p U L := by
  obtain ⟨π,f,b⟩ := book_exists A
  obtain ⟨d,c⟩ := decoder_exists V A.Q π f
  refine ⟨π,f,d,b,c,?_⟩
  intro G g p hp U m
  obtain ⟨_,_,L,_,_,_,_,l⟩ := successor_roster A name g m.1
  exact ⟨⟨L,l⟩,fun _ r => fixed_for_given A name b c g hp m r⟩

end IU13B2.Dyadic.FixLabels

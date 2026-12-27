import FixedCondition
/-! Interpret the settled condition for an arbitrary first generic over
this same ground that contains it. No comparison between candidates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {A : Stock V} {N π f d r D R a I X K : V.obj}

theorem written_up (g : Generic (first V) G) (book : Book V A.Q π f)
    (w : Written V π f R r) :
    let e := emb g
    Written (Ext g) (e.j π) (e.j f) (e.j R) (e.j r) := by
  let e := emb g
  dsimp only
  intro j l hj hl
  obtain ⟨i,hi,rfl⟩ := (e.members V.omega _).mp hj
  obtain ⟨k,hk,rfl⟩ := (e.members V.omega _).mp hl
  exact (bit_absolute e π r i k).trans ((w i k hi hk).trans (paint_absolute g book).symm)

structure Evaluates (g : Generic (first V) G) (A : Stock V) (N π f d r I X K : V.obj)
    (U L : (Ext g).obj) : Prop where
  decoded : Decoded (refresh A g) (g.name N) ((emb g).j d) ((emb g).j r) U L
  maximal : MaxByInclusion (refresh A g) (g.name N) U
  edges : ∀ x y, (Ext g).atPair (g.name N) x y ↔ Refines (successor A g) x y
  covers : ∀ x, (successor A g).valid x → ∃ y, (Ext g).mem y U ∧
    ∃ z : (Ext g).obj, Refines (successor A g) z x ∧ Refines (successor A g) z y
  written : Written (Ext g) ((emb g).j π) ((emb g).j f) L ((emb g).j r)
  decoder : Decoder (Ext g) (refresh A g).Q ((emb g).j π) ((emb g).j f) ((emb g).j d)
  output : (Ext g).app ((emb g).j d) ((emb g).j r) = L
  support : Support (refresh A g) U L ((emb g).j I) ((emb g).j X)
  exact_inputs : ∀ z, Mentioned (Ext g) L z ↔ ∃ x, V.mem x X ∧ (emb g).j x = z
  label_map : (Ext g).Map ((emb g).j K) ((emb g).j X) (C (Ext g))
  sub : (Ext g).sub ((emb g).j K) (F g)
  values : ∀ z, (Ext g).mem z ((emb g).j X) →
    (Ext g).atPair (F g) z ((Ext g).app ((emb g).j K) z) ∧
    (Ext g).app (F g) z = (Ext g).app ((emb g).j K) z

theorem Settled.evaluate (w : Settled A N d r D R I X K a)
    (name : EdgeName A N) (book : Book V A.Q π f) (decoder : Decoder V A.Q π f d)
    (stored : Stored A π f d r D R) (g : Generic (first V) G) (ha : a ∈ G) :
    Evaluates g A N π f d r I X K ((emb g).j D) ((emb g).j R) := by
  obtain ⟨u,m,e,c⟩ := w.decision.in_extension name g ha
  obtain ⟨mK,s,v⟩ := w.labels.evaluates w.fixed g ha
  have l := u.2.2.1
  exact ⟨u,m,e,c,written_up (A := A) g book stored.written,lift_decoder g decoder,
    (decode_absolute g decoder stored.real).trans (congrArg (emb g).j stored.decode),
    support_up g stored.sub w.support l,mentioned_iff g stored.sub w.support l,mK,s,v⟩

theorem Evaluates.each (g : Generic (first V) G) {U L : (Ext g).obj}
    (e : Evaluates g A N π f d r I X K U L)
    {i s H z : (Ext g).obj} (hi : (Ext g).mem i (Ext g).omega)
    (row : (Ext g).atPair L i ((Ext g).ordered s H)) (hz : (Ext g).mem z H) :
    (Ext g).atPair (F g) z ((Ext g).app ((emb g).j K) z) ∧
    (Ext g).app (F g) z = (Ext g).app ((emb g).j K) z :=
  e.values _ (e.support.row_input hi row hz)

end IU13B2.Dyadic.FixLabels

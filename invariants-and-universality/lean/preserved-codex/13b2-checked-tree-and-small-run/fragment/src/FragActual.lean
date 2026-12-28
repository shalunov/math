import FragSettled
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open StemCode FixLabels
variable {π e d r B₀ R I N : V.obj} {W : Stock V}

/-- Start with maximality in one actual extension. Build a fragment containing
the settled data, retaining the old filter parameters and the entire roster.
This quantifier order keeps the antichain fixed before taking the hull. -/
theorem actual [Countable V.obj] (l : List Formula) (params : List V.obj) (c : Count V S)
    (name : EdgeName W N) {G : Set V.obj} (g : Generic (first V) G) (hp : p ∈ G)
    {U : (Dyadic.Ext g).obj} (maximal : MaxByInclusion (refresh W g) (g.name N) U) :
    ∃ π e d r B₀ R I X K a L k χ H A T f F z,
      Book V W.Q π e ∧ Decoder V W.Q π e d ∧ Original g W π e d r B₀ R U L ∧
      a ∈ G ∧ Refines (first V) a p ∧ Settled W N d r B₀ R I X K a ∧
      Universe V k χ H ∧ V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧ V.mem N A ∧ V.mem p A ∧
      Response W l H A T f F z π e d r B₀ R I X K a ∧
      ¬ Slice.FailureIn V T V.omega (V.app f (C V)) (V.app f W.Q) a B₀ ∧
      Refines (first V) (V.sUnion F) p ∧
      ∀ (G' : Set V.obj) (g' : Generic (first V) G'), V.sUnion F ∈ G' →
        Evaluates g' W N π e d r I X K ((emb g').j B₀) ((emb g').j R) ∧
        ∀ x, (successor W g').valid x →
          ∃ y, (Dyadic.Ext g').mem y ((emb g').j B₀) ∧ Cross.Bound (successor W g') x y := by
  obtain ⟨π,e,d,b,k,w⟩ := maximality_and_labels W name
  obtain ⟨⟨L,t⟩,u⟩ := w G g p hp U maximal
  obtain ⟨r,B₀,R,_,I,X,K,a,o,_,_,_,m,_,q,s,_,_,stable⟩ := u L t
  obtain ⟨_,_,_,_,_,_,F,_,h,cs,j,y,v⟩ := response l (p :: params) c b k o.toStored s
  have no := Cross.absent name g o s
  have ref := v.master.refines
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,k,o,m,q,s,h,cs,
    fun _ n => j _ (List.mem_cons_of_mem _ n),y,j p (List.mem_cons_self ..),
    v,mt v.transfer.mpr no,ref.trans q,?_⟩
  intro G' g' hf
  exact ⟨(stable _ ref).2 _ g' hf,Cross.coverage g' (g'.weaker _ hf _ ref) o.sub no⟩

end IU13B2.Dyadic.Fragment

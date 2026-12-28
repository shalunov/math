import LoomDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

theorem no_across_reject (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (u : V.mem B U) (b : Across V Q (V.sUnion F) B)
    (m : V.mem a F) : ¬Reject V V.omega X Q B a := by
  rintro ⟨_,s,J,R,h,d⟩
  obtain ⟨_,i,rfl⟩ := d.1
  have v : Window V U X := ⟨o,r.points⟩
  obtain ⟨s₀,j⟩ := components o.transitive ((w _).mp i).1
  have l := o.map j (hands_inside r w i).2 d.2.1
    (fun _ k => o.transitive _ r.space _ (d.2.1.2 _ k).1)
  obtain ⟨_,_,y,k⟩ := b _ _ i
  exact ((v.defeat w ((r.entries _).mp (g.filter.sub _ m)).1 u s₀ j l).mp d).2.2.2 _ _ _ y rfl
    (.inr (revert_compare g.master.valid (down h (g.extendsFilter _ m).2.2)
      (fun _ e => ⟨_,(d.2.1.2 _ e).2⟩) k))

theorem dense_wide (o : CandidateOps V U) (c : CoveredCut V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) L)
    (n : V.mem N U) (t : ReadsTable V Q N F D) (m : DenseOn V Q L D) :
    ∃ B, V.mem B U ∧ V.sub B D ∧ Predense W B (V.sUnion F) := by
  obtain ⟨a,B,h,u,i,j,ab⟩ := across o.1 c r w q v s g.filter e n t m
  have key := o.1.1.1
  have no : ¬∃ b, V.mem b F ∧ Reject V V.omega X Q B b := by
    rintro ⟨_,x,z⟩
    exact no_across_reject key.toBasis r w g u ab x z
  have d := o.2 _ _ _ _ r.order r.space q u
  obtain ⟨x,l,z⟩ := meet_question g.filter d (by
    intro x a
    by_cases ex : ∃ y, BinaryNames.Below V P y x ∧ Reject V V.omega X Q B y
    · obtain ⟨_,b,f⟩ := ex
      exact ⟨_,b,.inl f⟩
    exact ⟨_,⟨a,a,refl _⟩,.inr ex⟩)
  have ban := z.resolve_left (fun bad => no ⟨_,l,bad⟩)
  obtain ⟨b,hb,y,y'⟩ := lower_pair g.filter h l
  obtain ⟨_,_,_,_,_,_,_,_,_,pred⟩ := same_candidate key r v s w y.1 u (down i m.1)
  have clear : ¬Slice.FailureIn V U V.omega X Q b B := by
    intro fail
    obtain ⟨_,k,l⟩ := from_failure key.toBasis r w y.1 u (fixed_up j y.2.2) fail
    exact ban ⟨_,finer k y',l⟩
  exact ⟨_,u,i,fun z j => pred clear z (z.weaker _ j _ (g.extendsFilter _ hb))⟩

end IU13B2.Dyadic.InternalTree.Loom

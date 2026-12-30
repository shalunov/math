import IU13BNativeRule5TarskiLower
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {U β W Small e a m c Par Var Global namedδ δ : V.obj}
  {Raw Names S T Two Three Four Five Six Seven EncName t Vt : V.obj}

theorem packed_all_iff (o : V.Ordinal β) (w : levels V β W)
    (tu : V.isTrans U) (wu : V.sub V.omega U)
    (tg : Tags V Small) (sp : V.mem (V.power Small) (V.app W β))
    (pk : Packs V (V.app W β) Small e a)
    {X : V.obj} (xl : V.mem X (V.app W β))
    (scope : ∀ j, V.mem j V.omega → V.sub (V.app a j) X)
    (read : TruthReads V (V.app W β) Small T S)
    (inside : ∀ b, V.mem b Raw → V.mem (V.ordered b m) Small) :
    PackedAll V U (V.app W β) Small V.omega V.empty V.one Seven Raw m e c T ↔
    DirectAll V U (V.app W β) Seven Raw m a c S := by
  have tr := w.trans o (at_top _ _)
  constructor
  · rintro ⟨d,dr,_,pd,edge,rfl,h⟩
    refine ⟨d,dr,edge,?_⟩
    intro x xv
    obtain ⟨f,fl,v,sh,sat⟩ := h x xv
    obtain ⟨b,pb,_⟩ := unpack tr v
    exact ⟨b,pb.1,(shift_iff tu wu tr pk pb xv).mp sh,(read _ _ _ pd fl pb).mp sat⟩
  · rintro ⟨d,dr,edge,h⟩
    refine ⟨d,dr,_,inside d dr,edge,rfl,?_⟩
    intro x xv
    obtain ⟨b,bm,sh,sat⟩ := h x xv
    obtain ⟨f,fl,v,pb⟩ := push_valid (U := U) o w tg sp xl scope bm sh xv
    exact ⟨f,fl,v,(shift_iff tu wu tr pk pb xv).mpr sh,
      (read _ _ _ (inside d dr) fl pb).mpr sat⟩

/-- The Tarski clauses on ordinary lower assignments give their
bounded object-language certificate. In the quantified clause we
construct a lower-rank code of the actual pushed stack. -/
theorem packed_frame (o : V.Ordinal β) (w : levels V β W)
    (tu : V.isTrans U) (wu : V.sub V.omega U)
    (tg : Tags V Small) (sp : V.mem (V.power Small) (V.app W β))
    (read : TruthReads V (V.app W β) Small T S)
    (gl : ∀ i y, V.atPair Global i y ↔ i = namedδ ∧ y = δ)
    (direct : DirectTarski V U (V.app W β) Two Three Four Five Six Seven Par Var Global Raw Names S)
    (stock : ∀ m, V.mem m U → CanonicalName V U V.omega (V.app W β) EncName t Vt m →
      V.mem m Names ∧ ∀ b, V.mem b Raw → V.mem (V.ordered b m) Small) :
    PackedFrame V U (V.app W β) Small V.omega V.empty V.one Two Three Four Five Six Seven
      Par Var namedδ δ Raw EncName t Vt T := by
  intro c cr m mu e el mn valid
  have tr := w.trans o (at_top _ _)
  obtain ⟨a,pk,X,xl,scope⟩ := unpack tr valid
  obtain ⟨nm,inside⟩ := stock m mu mn
  refine ⟨_,inside c cr,rfl,?_⟩
  rw [read _ _ _ (inside c cr) el pk,direct _ _ _ cr nm pk.1]
  exact (or_congr (packed_atomic_iff tr pk gl)
    (or_congr (packed_imp_iff el pk read inside)
      (packed_all_iff o w tu wu tg sp pk xl scope read inside))).symm

end IU13B1.RankClock.Rule5.Scope

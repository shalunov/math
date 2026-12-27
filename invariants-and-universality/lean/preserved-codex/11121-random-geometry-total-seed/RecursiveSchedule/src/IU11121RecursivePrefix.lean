import IU11121RecursiveInduction
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def UpTo (V : ZFCModel.{0}) (C n s m u : V.obj) :=
  ∀ z, V.mem z u ↔ V.mem z s ∨ (V.mem z m ∧ V.atPair C n z)

theorem upto (list : Lists V L) (hs : V.mem s L) (hm : V.mem m V.omega) (C n : V.obj) :
    ∃ u, V.mem u L ∧ UpTo V C n s m u := by
  obtain ⟨u,hu⟩ := V.cut V.omega (push s (push m (push C (V.env n))))
    (fun z => V.mem (z 0) (z 1) ∨ V.mem (z 0) (z 2) ∧ V.atPair (z 3) (z 4) (z 0)) (by sets16410)
  have fs := (list _).mp hs
  have h : UpTo V C n s m u := by
    intro z
    exact (hu _).trans ⟨And.right,fun h => ⟨h.elim (fs.1 _) (fun l => V.omega_ord.1 _ hm _ l.1),h⟩⟩
  exact ⟨u,(list _).mpr ⟨fun _ m => ((hu _).mp m).1,
    fin_cover fs.2 (finite_num V hm) _ (fun _ m => ((h _).mp m).imp_right And.left)⟩,h⟩

theorem clear_adjoin : Clear V A (V.adjoin t n) x ↔ Clear V A t x ∧ ¬ Below V A n x := by
  exact ⟨fun h => ⟨fun _ m => h _ ((V.adjoin_iff _ _ _).mpr (.inl m)),
    h _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩,
    fun h z m => ((V.adjoin_iff _ _ _).mp m).elim (h.1 _) (fun e => e.symm ▸ h.2)⟩

def Trigger (V : ZFCModel.{0}) (A B C r n m x y : V.obj) :=
  Below V A n x ∨ Below V B n y ∨
  ∃ l a, V.mem l m ∧ V.atPair C n l ∧ V.atPair r l a ∧ V.atPair a x y

theorem prefix_pattern (pu : Pattern V i A B r u (V.adjoin t n) e)
    (pa : Pattern V i A B r s t a) (up : UpTo V C n s m u)
    (hx : V.mem x i) (hy : V.mem y i) :
    V.atPair e x y ↔ V.atPair a x y ∧ ¬ Trigger V A B C r n m x y := by
  have eq : Avoid V r u x y ↔ Avoid V r s x y ∧ ¬ ∃ l b,
      V.mem l m ∧ V.atPair C n l ∧ V.atPair r l b ∧ V.atPair b x y := by
    refine ⟨fun h => ⟨fun _ _ v => h _ _ ((up _).mpr (.inl v)),
      fun ⟨_,_,v,w,z,k⟩ => h _ _ ((up _).mpr (.inr ⟨v,w⟩)) z k⟩,?_⟩
    rintro ⟨h,g⟩ l b hl lb hit
    rcases (up _).mp hl with v|⟨v,w⟩
    · exact h _ _ v lb hit
    exact g ⟨_,_,v,w,lb,hit⟩
  unfold Trigger
  rw [pu _ _ hx hy,pa _ _ hx hy,clear_adjoin,clear_adjoin,eq]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c,d⟩,e,f⟩
    exact ⟨⟨⟨a,c⟩,e⟩,fun h => h.elim b (fun k => k.elim d f)⟩
  rintro ⟨⟨⟨a,c⟩,e⟩,no⟩
  exact ⟨⟨⟨a,fun h => no (.inl h)⟩,c,fun h => no (.inr (.inl h))⟩,
    e,fun h => no (.inr (.inr h))⟩

theorem prefix_hit (pu : Pattern V i A B r u (V.adjoin t n) e)
    (pa : Pattern V i A B r s t a) (up : UpTo V C n s m u)
    (diff : Diff V.toSets a e w) (hx : V.mem x i) (hy : V.mem y i) :
    V.atPair w x y ↔ V.atPair a x y ∧ Trigger V A B C r n m x y := by
  have dw : V.atPair w x y ↔ V.atPair a x y ∧ ¬ V.atPair e x y := diff _
  rw [dw,prefix_pattern pu pa up hx hy]
  exact and_congr_right fun h => by rw [and_iff_right h,not_not]

theorem full_hit (ev : Evaluation V i b μ p d ρ A B C r)
    (pa : Pattern V i A B r s t a) (pe : Pattern V i A B r (V.adjoin s n) t e)
    (hn : V.mem n V.omega) (hx : V.mem x i) (hy : V.mem y i) :
    V.atPair e x y ↔ ∃ m, V.mem m V.omega ∧ V.atPair a x y ∧ Trigger V A B C r n m x y := by
  obtain ⟨v,hv⟩ := ev.sol.1 _ hn
  rw [pe _ _ hx hy,avoid_adjoin ev.sol hv, (ev.sol.2.2 _ _ hv).2.2 _ _ hx hy,
      not_not,← and_assoc,← pa _ _ hx hy]
  constructor
  · rintro ⟨h,b|b|⟨l,z,k,m,w⟩⟩
    · exact ⟨_,V.laws.infinity.1.1,h,.inl b⟩
    · exact ⟨_,V.laws.infinity.1.1,h,.inr (.inl b)⟩
    exact ⟨_,V.laws.infinity.1.2 _ (ev.child _ _ k),h,
      .inr (.inr ⟨_,_,(V.mem_succ _ _).mpr (.inr rfl),k,m,w⟩)⟩
  rintro ⟨_,_,h,b|b|⟨_,_,_,k,m,w⟩⟩
  · exact ⟨h,.inl b⟩
  · exact ⟨h,.inr (.inl b)⟩
  exact ⟨h,.inr (.inr ⟨_,_,k,m,w⟩)⟩

end
end IU11121.Spectra.Recursive

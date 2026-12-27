import IU11121RecursivePrefix
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Expansion (V : ZFCModel.{0}) (i d A B C r L s t n a m w : V.obj) :=
  ∃ u v z, V.mem u L ∧ V.mem v d ∧ UpTo V C n s m u ∧
    (∀ l, V.mem l z ↔ V.mem l t ∨ l = n) ∧
    Pattern V i A B r u z v ∧ Diff V.toSets a v w

theorem expansions (ev : Evaluation V i b μ p d ρ A B C r)
    (list : Lists V L) (hs : V.mem s L) (ht : V.mem t L) (hn : V.mem n V.omega)
    (ha : V.mem a d) (pa : Pattern V i A B r s t a)
    (he : V.mem e d) (pe : Pattern V i A B r (V.adjoin s n) t e) :
    ∃ f, V.Map f V.omega d ∧ Inc V.toSets f ∧ UnionSeq V.toSets f e ∧
      ∀ m, V.mem m V.omega → ∃ u v, V.mem u L ∧ V.mem v d ∧ UpTo V C n s m u ∧
        Pattern V i A B r u (V.adjoin t n) v ∧
        Add V.toSets (V.app ρ v) (V.app ρ (V.app f m)) (V.app ρ a) := by
  obtain ⟨T,hT⟩ := V.relate V.omega d
    (push i (push d (push A (push B (push C (push r (push L (push s (push t (push n (V.env a)))))))))))
    (fun z => Expansion V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10)
      (z 11) (z 12) (z 0) (z 1))
    (by unfold Expansion UpTo Pattern Clear Below Avoid Diff; sets16410)
  have sig := ev.law.2.1.2.1
  have parts (w) (mw : V.mem w d) := (V.laws.power_spec _ _).mp (sig.1 _ mw)
  obtain ⟨f,mf,val⟩ := select hT (by
    intro m hm
    obtain ⟨u,hu,up⟩ := upto list hs hm C n
    obtain ⟨v,hv,pv⟩ := pattern ev.law ev.sol ev.ra ev.rb
      ((list _).mp hu) ((list _).mp (list.adjoin ht hn))
    obtain ⟨w,dw⟩ := difference V.laws a v
    exact ⟨w,sig.2.2.1 _ _ _ ha hv dw,u,v,V.adjoin t n,hu,hv,up,V.adjoin_iff _ _,pv,dw⟩)
  have exp (m) (hm : V.mem m V.omega) : ∃ u v, V.mem u L ∧ V.mem v d ∧ UpTo V C n s m u ∧
      Pattern V i A B r u (V.adjoin t n) v ∧ Diff V.toSets a v (V.app f m) := by
    obtain ⟨u,v,z,hu,hv,up,hz,pv,dw⟩ := val m hm
    have eq : z = V.adjoin t n :=
      V.laws.ext _ _ fun l => (hz l).trans (V.adjoin_iff t n l).symm
    subst z
    exact ⟨_,_,hu,hv,up,pv,dw⟩
  have read (m) (hm : V.mem m V.omega) (x y) (hx : V.mem x i) (hy : V.mem y i) :
      V.atPair (V.app f m) x y ↔ V.atPair a x y ∧ Trigger V A B C r n m x y := by
    obtain ⟨_,_,_,_,up,pv,dw⟩ := exp m hm
    exact prefix_hit pv pa up dw hx hy
  refine ⟨f,mf,?_,?_,?_⟩
  · intro m hm z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (ev.law.2.1.1 _).mp (parts _ (mf.2 _ hm).1 _ hz)
    refine (read _ (V.laws.infinity.1.2 _ hm) _ _ hx hy).mpr ?_
    obtain ⟨ma,tr⟩ := (read _ hm _ _ hx hy).mp hz
    refine ⟨ma,tr.imp_right fun h => h.imp_right ?_⟩
    rintro ⟨l,v,hl,rst⟩
    exact ⟨_,v,(V.mem_succ _ _).mpr (.inl hl),rst⟩
  · intro z
    by_cases h : V.mem z p
    · obtain ⟨x,y,hx,hy,rfl⟩ := (ev.law.2.1.1 _).mp h
      exact (full_hit ev pa pe hn hx hy).trans (exists_congr fun m =>
        and_congr_right fun hm => (read _ hm _ _ hx hy).symm)
    exact iff_of_false (mt (parts _ he _) h) (fun ⟨_,hm,m⟩ => h (parts _ (mf.2 _ hm).1 _ m))
  intro m hm
  obtain ⟨u,v,hu,hv,up,pv,dw⟩ := exp m hm
  refine ⟨u,v,hu,hv,up,pv,(probability_diff ev.law.2.2.1 ha hv ?_ dw).2⟩
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (ev.law.2.1.1 _).mp (parts _ hv _ hz)
  exact ((prefix_pattern pv pa up hx hy).mp hz).1

end
end IU11121.Spectra.Recursive

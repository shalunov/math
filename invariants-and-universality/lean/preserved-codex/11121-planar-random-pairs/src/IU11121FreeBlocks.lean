import IU11121PairGraph
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem small_omega {m : V.obj} (inf : V.InfiniteCard m) : V.AtMost V.omega m := by
  rcases inf.2 with rfl | h
  · exact V.refl_bound _
  exact sub_bound (inf.1.1.1 _ h)

theorem whole_free_block (inf : V.InfiniteCard m) (big : ¬ V.AtMost k m)
    (supp : V.AtMost s m) (prev : V.sub u k) (count : V.AtMost u m) :
    ∃ w, V.sub w k ∧ ¬ V.AtMost w m ∧ ¬ FiniteSet V w ∧
      ∀ z, V.mem z w → ¬ V.mem z u ∧ ∀ n, ¬ V.mem (V.ordered z n) s := by
  obtain ⟨T,ht⟩ := V.cut k (V.env s)
    (fun e => ∃ n, V.atPair (e 1) (e 0) n) (by sets16410)
  have h (z) : V.mem z T ↔ V.mem z k ∧ ∃ n, V.atPair s z n := ht z
  obtain ⟨A,hA⟩ := V.relate T s (V.env s)
    (fun e => ∃ n, e 1 = V.ordered (e 0) n) (by sets16410)
  have sm : V.AtMost T s := by
    apply disjoint_codes hA
    · intro z hz
      obtain ⟨_,n,p⟩ := (h _).mp hz
      exact ⟨V.ordered z n,p,n,rfl⟩
    · rintro a d y _ _ _ ⟨n,e⟩ ⟨l,q⟩
      exact (ordered_inj (M := V) (e.symm.trans q)).1
  obtain ⟨r,rk,rm,tr,ur⟩ := Extension.double_bound (V := V) inf
    (a := T) (fun z hz => ((h _).mp hz).1) prev (ZFCModel.trans sm supp) count
  obtain ⟨w,dw⟩ := difference V.laws k r
  have wk : V.sub w k := fun _ hz => ((dw _).mp hz).1
  have large : ¬ V.AtMost w m := by
    intro no
    obtain ⟨q,_,qm,rq,wq⟩ := Extension.double_bound (V := V) inf rk wk rm no
    apply big
    refine ZFCModel.trans (sub_bound ?_) qm
    intro a ha
    by_cases hr : V.mem a r
    · exact rq _ hr
    exact wq _ ((dw _).mpr ⟨ha,hr⟩)
  refine ⟨w,wk,large,?_,?_⟩
  · rintro ⟨n,hn,en⟩
    exact large (ZFCModel.trans (small_of_equinum en)
      (ZFCModel.trans (sub_bound (V.omega_ord.1 _ hn)) (small_omega inf)))
  intro z hz
  obtain ⟨zk,nr⟩ := (dw _).mp hz
  exact ⟨fun m => nr (ur _ m),fun n a => nr (tr _ ((h z).mpr ⟨zk,n,a⟩))⟩

theorem outside_family (fair : FairProduct V.toSets k j x b g)
    (inf : V.InfiniteCard m) (big : ¬ V.AtMost k m)
    (si : V.sub i m) (fam : V.Map f i b) (prev : V.sub u k) (count : V.AtMost u m) :
    ∃ s w, V.sub s j ∧ V.AtMost s m ∧ (∀ z, V.mem z i → Controls V x (V.app f z) s) ∧
      V.sub w k ∧ ¬ V.AtMost w m ∧ ¬ FiniteSet V w ∧
      ∀ z, V.mem z w → ¬ V.mem z u ∧ ∀ n, ¬ V.mem (V.ordered z n) s := by
  obtain ⟨s,sj,sm,su⟩ := Extension.joint_support (V := V) (j := j) (x := x) inf si fam (by
    intro z hz
    obtain ⟨s,sj,sw,c⟩ := Extension.ground_support (V := V) fair (fam.2 z hz).1
    exact ⟨s,sj,ZFCModel.trans sw (small_omega inf),c⟩)
  obtain ⟨w,wk,bw,iw,free⟩ := whole_free_block inf big sm prev count
  exact ⟨s,w,sj,sm,su,wk,bw,iw,free⟩

end
end IU11121.ProductSpace

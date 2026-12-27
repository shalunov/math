import IU11121RecursiveNull
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem restore (pr : Pruned V A C x D) (hv : Truth V V.empty B D u y v) :
    ∃ w, Truth V A B C x y w ∧ ∀ n, V.mem n w ↔ V.mem n v ∧ ¬ Below V A n x := by
  obtain ⟨w,hw⟩ := V.cut v (push A (V.env x))
    (fun z => ¬ Below V (z 1) (z 0) (z 2)) (by unfold Below; sets16410)
  have val (n) : V.mem n w ↔ V.mem n v ∧ ¬ Below V A n x := hw n
  refine ⟨w,⟨fun _ m => hv.1 _ ((val _).mp m).1,?_⟩,val⟩
  intro n hn
  have seen : Seen V D n v ↔ Seen V C n w := by
    refine exists_congr fun m => ?_
    rw [pr,val,and_assoc]
    exact and_congr Iff.rfl and_comm
  have no : ¬ Below V V.empty n u := fun ⟨_,e,_⟩ => V.laws.empty_spec _ e
  rw [val,hv.2 _ hn,or_iff_right no,seen,and_comm]
  exact (not_or).symm

theorem forced_empty (hn : V.mem n V.omega) (hx : V.mem x i)
    (dec : Decodes V i A B C n a) (sec : SectionAt V.toSets i a x s)
    (off : Below V A n x) : s = V.empty := by
  apply V.laws.ext
  intro y
  refine iff_of_false ?_ (V.laws.empty_spec _)
  intro m
  obtain ⟨hy,l⟩ := (sec _).mp m
  obtain ⟨v,hv,h⟩ := dec _ _ hx hy
  exact (hv.2 _ hn).mp (h.mpr l) (.inl off)

theorem slice_decode (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (prog : Program V i Q U A B C) (dec : Decodes V i A B C n a)
    (hn : V.mem n V.omega) (hx : V.mem x i) (sec : SectionAt V.toSets i a x s)
    (pr : Pruned V A C x D) (prog' : Program V i Q U V.empty B D)
    (on : ¬ Below V A n x) (rect : ProdSet V.toSets i s e) :
    Decodes V i V.empty B D n e := by
  obtain ⟨_,_,read⟩ := interpret bi prod sq prog' hn
  intro u y hu hy
  obtain ⟨v,hv,_⟩ := read _ _ hu hy
  obtain ⟨w,hw,m⟩ := restore pr hv
  obtain ⟨z,hz,h⟩ := dec _ _ hx hy
  obtain rfl := prog.2.2.2.2.2.unique hw hz
  refine ⟨v,hv,?_⟩
  exact (and_iff_left on).symm.trans ((m _).symm.trans (h.trans
    ((and_iff_right hy).symm.trans ((sec _).symm.trans
      ((and_iff_right hu).symm.trans (prod_mem rect).symm)))))

theorem law_second (law : Law V i b μ p d ρ) (hs : V.mem s b) :
    ∃ e, V.mem e d ∧ ProdSet V.toSets i s e ∧ V.app ρ e = V.app μ s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ind⟩ := law.2.2.2.2
  obtain ⟨e,pr,h⟩ := ind.2.2.2.2.2.1 s hs
  exact ⟨e,law.2.1.2.2.1 _ ⟨_,_,law.1.2.1.1.2.1,hs,pr⟩,pr,h⟩

end
end IU11121.Spectra.Recursive

import IU11121SplitCopies
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing
theorem agree_view (sp : Space V j x) (sj : V.sub s j)
    (mh : Lens V i y j x h p) (mr : Lens V i y j x r q)
    (eq : ∀ u, V.mem u j → V.mem u s → V.app h u = V.app r u)
    (ctrl : Controls V x a s) (hz : V.mem z y) :
    V.mem (V.app p z) a ↔ V.mem (V.app q z) a := by
  have mp := (mh.mp.2 _ hz).1
  have mq := (mr.mp.2 _ hz).1
  apply ctrl _ _ mp mq
  intro u v hu
  have uj := sj _ hu
  have e := (mh.view z hz u uj).trans ((congrArg (V.app z) (eq u uj hu)).trans
    (mr.view z hz u uj).symm)
  have hp := (sp _).mp mp
  have hq := (sp _).mp mq
  exact ⟨fun w => (e.symm.trans (map_at hp w)) ▸ (hq.2 _ uj).2,
    fun w => (e.trans (map_at hq w)) ▸ (hp.2 _ uj).2⟩

/-- Independence of arbitrary ground events carried by disjoint sets
of coordinates. This covers every internally countable support, even
when its members are not externally standard. -/
theorem support_law (P : Data V j x b c f g) (ha : V.mem a b) (hd : V.mem d b)
    (sj : V.sub s j) (tj : V.sub t j) (dis : Disjoint V.toSets s t)
    (ca : Controls V x a s) (cd : Controls V x d t)
    (cap : Intersection V.toSets a d e) :
    V.mem e b ∧ CutProduct V (V.app g a) (V.app g d) (V.app g e) := by
  obtain ⟨i,cart⟩ := V.cartesian V.two j
  obtain ⟨h,l,r,mh,ih,ml,il,mr,ir,apart,hs,lt⟩ := two_copies cart dis
  obtain ⟨y,b',c',f',g',M⟩ := Data.for_bits V i
  obtain ⟨p,mp,vp⟩ := project_map M.alg.1 P.alg.1 mh
  obtain ⟨q,mq,vq⟩ := project_map M.alg.1 P.alg.1 ml
  obtain ⟨w,mw,vw⟩ := project_map M.alg.1 P.alg.1 mr
  have Lx : Lens V i y j x h p := ⟨mh,ih,mp,vp⟩
  have Ly : Lens V i y j x l q := ⟨ml,il,mq,vq⟩
  have Lz : Lens V i y j x r w := ⟨mr,ir,mw,vw⟩
  have he := P.cap ha hd cap
  obtain ⟨u,mu,pr,eq,_⟩ := Lz.law_readout M P he
  refine ⟨he,?_⟩
  rw [← eq]
  apply axes_independent M P Lx Ly apart ha hd mu
  intro z
  rw [pr]
  refine and_congr_right fun hz => ?_
  rw [cap,agree_view P.alg.1 sj Lx Lz hs ca hz,agree_view P.alg.1 tj Ly Lz lt cd hz]

/-- Independence applies to the truth events for all queries of a
code, irrespective of the number of coordinates they inspect. -/
theorem word_law {W : ZFCModel.{0}} {R : RandomOver V W k} {T : W.obj}
    (P : Data V R.bits R.space R.events c f R.ν)
    (sj : V.sub s R.bits) (m : OnBits R s Y T) (hy : V.mem y Y) :
    ∃ a, V.mem a R.events ∧ Controls V R.space a s ∧
      (W.mem (R.old y) T ↔ W.mem (R.old a) R.G) ∧
      ∀ t d, V.sub t R.bits → Disjoint V.toSets s t → V.mem d R.events →
        Controls V R.space d t →
        ∃ e, Intersection V.toSets a d e ∧ V.mem e R.events ∧
          CutProduct V (V.app R.ν a) (V.app R.ν d) (V.app R.ν e) := by
  obtain ⟨_,q,w,_,oq,mw,h⟩ := m
  obtain ⟨n,hn,rfl⟩ := oq _ hy
  have ma := (mw.2 n hn).1
  obtain ⟨ca,ev⟩ := h n hn
  refine ⟨_,ma,ca,ev,?_⟩
  intro t d tj dis md cd
  obtain ⟨e,cap⟩ := intersection V.laws (V.app w n) d
  exact ⟨e,cap,support_law P ma md sj tj dis ca cd cap⟩

end
end IU11121.Spectra

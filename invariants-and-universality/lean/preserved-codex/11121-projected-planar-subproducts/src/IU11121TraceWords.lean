import IU11121TraceGeneric
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}

def Matches {V W W' : ZFCModel.{0}} {k l : V.obj} (R : RandomOver V W k)
    (R' : RandomOver V W' l) (Y : V.obj) (a : W.obj) (a' : W'.obj) :=
  W.sub a (R.old Y) ∧ W'.sub a' (R'.old Y) ∧
    ∀ z, W.mem (R.old z) a ↔ W'.mem (R'.old z) a'

theorem Matches.symm {a : W.obj} {a' : W'.obj} (h : Matches R R' Y a a') :
    Matches R' R Y a' a := ⟨h.2.1,h.1,fun z => (h.2.2 z).symm⟩

theorem move_words {T : W.obj} (sub : W.sub T (R.old Y))
    (mq : V.Map q V.omega Y) (oq : V.Onto q V.omega Y) (mf : V.Map f V.omega b)
    (ev : ∀ n, V.mem n V.omega →
      (W.mem (R.old (V.app q n)) T ↔ W'.mem (R'.old (V.app f n)) R'.G)) :
    ∃ T', Matches R R' Y T T' := by
  obtain ⟨T',hh⟩ := W'.cut (R'.old Y)
    (push (R'.old V.omega) (push (R'.old q) (push (R'.old f) (W'.env R'.G))))
    (fun e => ∃ n a, W'.mem n (e 1) ∧ W'.atPair (e 2) n (e 0) ∧ W'.atPair (e 3) n a ∧
      W'.mem a (e 4)) (by int16410)
  refine ⟨T',sub,fun z m => ((hh z).mp m).1,?_⟩
  intro z
  constructor
  · intro h
    have hz := (lift_mem R _ _).mp (sub _ h)
    obtain ⟨n,hn,rfl⟩ := oq z hz
    exact (hh _).mpr ⟨(lift_mem R' _ _).mpr hz,_,_,(lift_mem R' _ _).mpr hn,
      (lift_edge R' _ _ _).mpr (mq.2 n hn).2,(lift_edge R' _ _ _).mpr (mf.2 n hn).2,
      (ev _ hn).mp h⟩
  intro h
  obtain ⟨_,n,a,mn,hq,hf,ha⟩ := (hh _).mp h
  obtain ⟨i,hi,rfl⟩ := (R'.membership _ _).mp mn
  have eq := map_at mq ((lift_edge R' _ _ _).mp hq)
  have eq' := ((lift_map R' mf).2 _ hi).symm.trans (map_at (lift_map R' mf).1 hf)
  rw [← eq]
  exact (ev i hi).mpr (eq'.symm ▸ ha)

def Subproduct {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l) (p : V.obj) :=
  V.sub l k ∧ V.AtMost l V.omega ∧ V.sub R'.bits R.bits ∧
    Meas V.toSets R.space R.events R'.space R'.events p ∧ Restricts V R.space R'.bits p ∧
    (∀ a t, V.mem a R'.events → Pre V.toSets R.space p a t →
      V.app R.ν t = V.app R'.ν a ∧
      (W.mem (R.old t) R.G ↔ W'.mem (R'.old a) R'.G))

theorem Subproduct.lower (h : Subproduct R R' p) (alg : Algebra V R.bits R.space R.events)
    (cut : Algebra V R'.bits R'.space R'.events)
    {T : W.obj} (hs : V.sub s R'.bits) (m : OnBits R s Y T) :
    ∃ T', Matches R R' Y T T' := by
  obtain ⟨sub,q,f,mq,oq,mf,hf⟩ := m.widen hs
  obtain ⟨v,mv,fill⟩ := filler_meas alg cut h.2.2.1
  obtain ⟨w,mw,read⟩ := gather mv.1 mf (fun n hn => mv.2 _ (mf.2 n hn).1)
  refine move_words sub mq oq mw ?_
  intro n hn
  have pre := recover alg cut h.2.2.1 h.2.2.2.1.1 h.2.2.2.2.1 mv.1 fill (mf.2 _ hn).1
    (hf _ hn).1 (read n hn)
  exact (hf n hn).2.trans (h.2.2.2.2.2 _ _ (mw.2 _ hn).1 pre).2

theorem Subproduct.raise (h : Subproduct R R' p) (all : CodeSupport R')
    (sm : V.AtMost Y V.omega) (ne : ∃ n, V.mem n Y)
    {T' : W'.obj} (sub : W'.sub T' (R'.old Y)) :
    ∃ T, Matches R R' Y T T' := by
  obtain ⟨_,_,_,_,q,f,mq,oq,mf,hf⟩ := all _ sm ne T' sub
  have mp := h.2.2.2.1
  obtain ⟨w,mw,read⟩ := gather mp.1 mf (fun n hn => mp.2 _ (mf.2 _ hn).1)
  obtain ⟨T,mt⟩ := move_words (R' := R) sub mq oq mw (fun n hn =>
    (hf _ hn).2.trans (h.2.2.2.2.2 _ _ (mf.2 _ hn).1 (read n hn)).2.symm)
  exact ⟨T,mt.symm⟩

end
end IU11121.Spectra

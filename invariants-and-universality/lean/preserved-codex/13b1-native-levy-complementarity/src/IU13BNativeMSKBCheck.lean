import IU13BNativeMSFrozenPrefix
import IU13BNativeConstrainedWordInclusion

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem kb_word_is_check {a b i j : M.obj} (e : Inclusion M E)
    (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (am : M.Map a i M.omega) (bm : M.Map b j M.omega) :
    KBLtWord E (e.j a) (e.j b) ↔ KBLtWord M a b := by
  have im := map_image e am
  have jm := map_image e bm
  rw [e.natural] at im jm
  have iw' : E.mem (e.j i) E.omega := e.natural ▸ (e.mem _ _).mpr iw
  have jw' : E.mem (e.j j) E.omega := e.natural ▸ (e.mem _ _).mpr jw
  have agree {d} (di : M.sub d i) (dj : M.sub d j) :
      WordAgree E (e.j d) (e.j a) (e.j b) ↔ WordAgree M d a b := by
    constructor
    · intro p k kd
      have ee := p _ ((e.mem _ _).mpr kd)
      exact e.inj _ _ ((app_image e am (di _ kd)).symm.trans (ee.trans (app_image e bm (dj _ kd))))
    · intro p k kd
      obtain ⟨k,kk,rfl⟩ := (e.members _ _).mp kd
      rw [app_image e am (di _ kk),app_image e bm (dj _ kk),p _ kk]
  have lt {d} (di : M.mem d i) (dj : M.mem d j) :
      E.mem (E.app (e.j a) (e.j d)) (E.app (e.j b) (e.j d)) ↔
      M.mem (M.app a d) (M.app b d) := by
    rw [app_image e am di,app_image e bm dj]
    exact e.mem _ _
  have main : KBLt E (e.j i) (e.j a) (e.j j) (e.j b) ↔ KBLt M i a j b := by
    constructor
    · rintro (⟨ji,h⟩|⟨d,di,dj,p,ab⟩)
      · have ji' := (e.mem _ _).mp ji
        exact .inl ⟨ji',(agree (M.omega_ord.2.1 _ iw _ ji') (fun _ z => z)).mp h⟩
      · obtain ⟨d,di',rfl⟩ := (e.members _ _).mp di
        have dj' := (e.mem _ _).mp dj
        exact .inr ⟨_,di',dj',(agree (M.omega_ord.2.1 _ iw _ di')
          (M.omega_ord.2.1 _ jw _ dj')).mp p,(lt di' dj').mp ab⟩
    · rintro (⟨ji,h⟩|⟨d,di,dj,p,ab⟩)
      · exact .inl ⟨(e.mem _ _).mpr ji,(agree (M.omega_ord.2.1 _ iw _ ji) (fun _ z => z)).mpr h⟩
      · exact .inr ⟨_,(e.mem _ _).mpr di,(e.mem _ _).mpr dj,
          (agree (M.omega_ord.2.1 _ iw _ di) (M.omega_ord.2.1 _ jw _ dj)).mpr p,(lt di dj).mpr ab⟩
  constructor
  · rintro ⟨i',j',_,_,a',b',p⟩
    rw [word_length_unique a' im,word_length_unique b' jm] at p
    exact ⟨_,_,iw,jw,am,bm,main.mp p⟩
  · rintro ⟨i',j',_,_,a',b',p⟩
    rw [word_length_unique a' am,word_length_unique b' bm] at p
    exact ⟨_,_,iw',jw',im,jm,main.mpr p⟩

theorem kb_relation_is_check {F Q R : M.obj} (e : Inclusion M E)
    (w : words M F) (s : M.sub Q F) (r : M.Rel Q Q R (KBLtWord M)) :
    E.Rel (e.j Q) (e.j Q) (e.j R) (KBLtWord E) := by
  refine ⟨?_,?_⟩
  · intro z za
    obtain ⟨t,ta,rfl⟩ := (e.members _ _).mp za
    obtain ⟨a,b,aq,bq,rfl⟩ := r.1 _ ta
    exact ⟨_,_,(e.mem _ _).mpr aq,(e.mem _ _).mpr bq,e.ordered _ _⟩
  · intro a b aq bq
    obtain ⟨a,aa,rfl⟩ := (e.members _ _).mp aq
    obtain ⟨b,bb,rfl⟩ := (e.members _ _).mp bq
    obtain ⟨i,iw,am⟩ := (w _).mp (s _ aa)
    obtain ⟨j,jw,bm⟩ := (w _).mp (s _ bb)
    exact (e.graph _ _ _).trans ((r.2 _ _ aa bb).trans (kb_word_is_check e iw jw am bm).symm)

end IU13B1.NativeProjection

import IU11121RowsLocalCode
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem binary_value (mr : V.Map r j V.two) (mi : V.mem i j) :
    V.app r i = V.one ↔ V.atPair r i V.one :=
  ⟨fun h => h ▸ (mr.2 _ mi).2,map_at mr⟩

theorem binary_agree (ma : V.Map a j V.two) (md : V.Map d j V.two) (mi : V.mem i j)
    (iff : V.atPair a i V.one ↔ V.atPair d i V.one) :
    ∀ y, V.atPair a i y ↔ V.atPair d i y := by
  rw [← binary_value ma mi,← binary_value md mi] at iff
  have eq : V.app a i = V.app d i := by
    rcases (two_iff V.laws _).mp (ma.2 _ mi).1 with e|e
    · rcases (two_iff V.laws _).mp (md.2 _ mi).1 with h|h
      · exact e.trans h.symm
      exact (iff.mpr h).trans h.symm
    exact e.trans (iff.mp e).symm
  exact fun y => ⟨fun p => (eq.symm.trans (map_at ma p)) ▸ (md.2 _ mi).2,
    fun p => (eq.trans (map_at md p)) ▸ (ma.2 _ mi).2⟩

def PatternPass (V : ZFCModel.{0}) (L D : V.obj) (bit : V.obj → Prop) :=
  ∃ Z, V.mem Z L ∧ ∃ H, V.mem H L ∧ V.atPair D Z H ∧
    ∀ m, V.mem m V.omega → V.mem m Z → (V.mem m H ↔ bit m)

theorem read_patterns (R : RandomOver V W k) (P : Data V R.bits R.space R.events c f R.ν)
    {U' : W.obj} (arr : ArrayBit R U') (li : Lists V L) (ss : V.sub s R.bits)
    (mh : V.Map h s V.omega) (ih : V.InjOn h s) (me : V.mem e R.events)
    (fu : FiniteSubset V.toSets u s) (ctr : Controls V R.space e u)
    (tab : ∀ Z H, V.mem Z L → V.mem H L →
      (V.atPair D Z H ↔ Pattern V V.one V.omega R.space s h e Z H))
    (bit : V.obj → Prop)
    (read : ∀ i, V.mem i s → (bit (V.app h i) ↔ W.app U' (R.old i) = R.old V.one)) :
    W.mem (R.old e) R.G ↔ PatternPass V L D bit := by
  have deal (i y) (mi : V.mem i s) (my : V.mem y R.space)
      (hy : W.app U' (R.old i) = R.old (V.app y i)) :
      bit (V.app h i) ↔ V.atPair y i V.one := by
    rw [read _ mi,hy,← binary_value ((P.alg.1 _).mp my) (ss _ mi)]
    exact ⟨R.inj _ _,congrArg R.old⟩
  constructor
  · intro hit
    obtain ⟨y,my,match'⟩ := match_finitely R P arr hit ⟨fun _ m => ss _ (fu.1 _ m),fu.2⟩
    obtain ⟨Z,H,mZ,mH,pa,lo,hi⟩ := make_pattern li mh ih fu ctr my
    refine ⟨Z,mZ,H,mH,(tab _ _ mZ mH).mpr pa,?_⟩
    intro m _ mm
    obtain ⟨i,mi,rfl⟩ := lo _ mm
    exact (hi _ mi).trans (deal _ _ (fu.1 _ mi) (P.sub me _ my) (match' _ mi)).symm
  rintro ⟨Z,mZ,H,mH,hd,pass⟩
  obtain ⟨v,y,vs,fv,ctrl,my,dom,one⟩ := (tab _ _ mZ mH).mp hd
  obtain ⟨d,df⟩ := difference V.laws R.space e
  by_contra no
  obtain ⟨z,mz,match'⟩ := match_finitely R P arr ((test_compl R P me df).mpr no)
    ⟨fun _ m => ss _ (vs _ m),fv⟩
  obtain ⟨zx,nz⟩ := (df _).mp mz
  apply nz
  have yx := P.sub me _ my
  apply (ctrl y z yx zx _).mp my
  intro i _ mi
  obtain ⟨mm,ph⟩ := mh.2 i (vs _ mi)
  exact binary_agree ((P.alg.1 _).mp yx) ((P.alg.1 _).mp zx) (ss _ (vs _ mi))
    (((one _ _ mi ph).symm.trans (pass _ mm ((dom _).mpr ⟨i,mi,ph⟩))).trans
      (deal _ _ (vs _ mi) zx (match' _ mi))) _

end
end IU11121.Spectra.FreshRows

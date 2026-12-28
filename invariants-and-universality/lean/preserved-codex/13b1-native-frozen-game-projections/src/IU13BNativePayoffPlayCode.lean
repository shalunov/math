import IU13BNativePayoffBaire
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

def NativePlayWitness (V : ZFCModel.{0}) (π e u v a b f p z : V.obj) :=
  NativeTotalGraph V π f ∧ NativeTotalGraph V π p ∧ NativeTotalGraph V π z ∧
    ∀ n, V.mem n V.omega → NativeBitStage V π e u v a b f n

def NativeBitPath (V : ZFCModel.{0}) (π WL WR WB x z : V.obj) :=
  NativeBitMalformed V π WB x z ∨ ∀ n, V.mem n V.omega → NativeBitLevel V π WL WR x z n

def NativePlayUniversal (V : ZFCModel.{0}) (π WL WR WB HL HB HE R S x a b p z i q : V.obj) :=
  NativeTotalGraph V π q →
    ((i = V.empty ∧ NativeBitPath V π WL WR WB x z ∧ NativeNumericHit V π HL HB HE R a b p q) ∨
     (i ≠ V.empty ∧ ¬NativeBitPath V π WL WR WB x q ∧ NativeNumericHit V π HL HB HE S a b p q))

theorem native_play_iff_code {π F d k WL WR WB HL HB HE R S x e u v : V.obj}
    (grid : Grid V π)
    (hr : ∀ b c, V.Map b V.omega V.omega →
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π c i j ↔ V.atPair b i j)) →
      (NativeBitPath V π WL WR WB x c ↔ pathCheck V F d x b))
    (hit : ∀ R a b p q P Q,
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π p i j ↔ V.atPair P i j)) →
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π q i j ↔ V.atPair Q i j)) →
      (NativeNumericHit V π HL HB HE R a b p q ↔ Hit V V.omega k R a b P Q)) :
    Play V F d k R S x e u v ↔
    ∃ a b f p z i, real V a ∧ real V b ∧ real V f ∧ real V p ∧ real V z ∧ V.mem i V.omega ∧
      NativePlayWitness V π e u v a b f p z ∧
      ∀ q, real V q → NativePlayUniversal V π WL WR WB HL HB HE R S x a b p z i q := by
  constructor
  · rintro ⟨a,b,f,ar,br,fm,stage,i,p,z,iw,pm,zm,h⟩
    obtain ⟨fc,fcr,ft,fg⟩ := native_encode_graph grid fm
    obtain ⟨pc,pcr,pt,pg⟩ := native_encode_graph grid pm
    obtain ⟨zc,zcr,zt,zg⟩ := native_encode_graph grid zm
    refine ⟨a,b,fc,pc,zc,i,ar,br,fcr,pcr,zcr,iw,⟨ft,pt,zt,fun n hn =>
      (native_bit_stage_exact hn fm fg).mpr (stage _ hn)⟩,?_⟩
    intro q _ qt
    obtain ⟨Q,Qm,Qread⟩ := native_decode_graph qt
    rcases h Q Qm with ⟨i,pp,open'⟩|⟨i,no,open'⟩
    · exact .inl ⟨i,(hr _ _ zm zg).mpr pp,(hit _ _ _ _ _ _ _ pg Qread).mpr open'⟩
    · exact .inr ⟨i,fun e => no ((hr _ _ Qm Qread).mp e),(hit _ _ _ _ _ _ _ pg Qread).mpr open'⟩
  · rintro ⟨a,b,fc,pc,zc,i,ar,br,_,_,_,iw,⟨ft,pt,zt,st⟩,h⟩
    obtain ⟨f,fm,fg⟩ := native_decode_graph ft
    obtain ⟨p,pm,pg⟩ := native_decode_graph pt
    obtain ⟨z,zm,zg⟩ := native_decode_graph zt
    refine ⟨a,b,f,ar,br,fm,fun n hn => (native_bit_stage_exact hn fm fg).mp (st _ hn),
      i,p,z,iw,pm,zm,?_⟩
    intro q qm
    obtain ⟨qc,qr,qt,qg⟩ := native_encode_graph grid qm
    rcases h qc qr qt with ⟨i,pp,open'⟩|⟨i,no,open'⟩
    · exact .inl ⟨i,(hr _ _ zm zg).mp pp,(hit _ _ _ _ _ _ _ pg qg).mp open'⟩
    · exact .inr ⟨i,fun e => no ((hr _ _ qm qg).mpr e),(hit _ _ _ _ _ _ _ pg qg).mp open'⟩

end IU13B1.Skipped

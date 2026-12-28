import IU13BNativePayoffWordBank
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {F d P L R B x b n : V.obj}

def NativeNumericLevel (V : ZFCModel.{0}) (L R x b n : V.obj) :=
  ∃ c, V.mem c V.omega ∧ V.atPair L c n ∧ V.mem c x ∧
    ∀ i z, V.mem i V.omega → V.mem z V.omega →
      V.atPair R c (V.ordered i z) → V.atPair b i z

theorem native_numeric_level (hn : V.mem n V.omega)
    (dm : V.Map d F V.omega)
    (di : ∀ s t c, V.mem s F → V.mem t F → V.atPair d s c → V.atPair d t c → s = t)
    (p : V.Product V.omega V.omega P)
    (l : V.Rel V.omega V.omega L (fun c n => ∃ s, V.mem s F ∧ V.atPair d s c ∧ V.Map s n V.omega))
    (r : V.Rel V.omega P R (fun c p => ∃ s i z, V.mem s F ∧ V.atPair d s c ∧
      p = V.ordered i z ∧ V.atPair s i z)) :
    NativeNumericLevel V L R x b n ↔ NativeLevel V F d x b n := by
  constructor
  · rintro ⟨c,cw,cl,cx,rows⟩
    obtain ⟨s,sf,dc,sm⟩ := (l.2 _ _ cw hn).mp cl
    refine ⟨s,sf,sm,?_,map_at dm dc ▸ cx⟩
    intro p' sp
    obtain ⟨i,hi,rfl⟩ := sm.1 _ sp
    have iw := V.omega_ord.1 _ hn _ hi
    have zw := (sm.2 _ hi).1
    exact rows _ _ iw zw ((r.2 _ _ cw ((p _).mpr ⟨i,_,iw,zw,rfl⟩)).mpr
      ⟨s,i,_,sf,dc,rfl,(sm.2 _ hi).2⟩)
  · rintro ⟨s,sf,sm,sb,cx⟩
    obtain ⟨cw,dc⟩ := dm.2 _ sf
    refine ⟨_,cw,(l.2 _ _ cw hn).mpr ⟨s,sf,dc,sm⟩,cx,?_⟩
    intro i z iw zw edge
    obtain ⟨t,i',z',tf,dt,eq,hit⟩ := (r.2 _ _ cw ((p _).mpr ⟨i,z,iw,zw,rfl⟩)).mp edge
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    obtain rfl := di _ _ _ tf sf dt dc
    exact sb _ hit

theorem native_numeric_malformed (dm : V.Map d F V.omega) (bm : V.Map b V.omega V.omega)
    (r : V.Rel V.omega V.omega B (fun c b => ∃ s t, V.mem s F ∧ V.mem t F ∧
      V.atPair d s c ∧ V.atPair d t b ∧ V.sub s t)) :
    NativeMalformed V F d x b ↔
      V.atPair B (V.app b V.empty) (V.app b V.one) ∧
      V.mem (V.app b V.one) x ∧ ¬V.mem (V.app b V.empty) x := by
  have w₀ : V.mem V.empty V.omega := V.laws.infinity.1.1
  have w₁ : V.mem V.one V.omega := V.laws.infinity.1.2 _ w₀
  rw [r.2 _ _ (bm.2 _ w₀).1 (bm.2 _ w₁).1]
  constructor
  · rintro ⟨s,t,sF,tF,l,h,sub,yes,no⟩
    exact ⟨⟨s,t,sF,tF,l ▸ (dm.2 _ sF).2,h ▸ (dm.2 _ tF).2,sub⟩,h ▸ yes,l ▸ no⟩
  · rintro ⟨⟨s,t,sF,tF,l,h,sub⟩,yes,no⟩
    exact ⟨s,t,sF,tF,map_at dm l,map_at dm h,sub,(map_at dm h).symm ▸ yes,(map_at dm l).symm ▸ no⟩

end IU13B1.Skipped

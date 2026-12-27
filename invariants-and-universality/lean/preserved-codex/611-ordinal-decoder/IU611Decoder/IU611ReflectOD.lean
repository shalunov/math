import IU611DefiningStack

/-! Uniqueness by a global pure formula implies the internal rank-stage definition used by the ordinal decoder. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj}

def exactEnv (M : Sets.{u}) (u : M.obj) : IU622.Env M M.obj :=
  ⟨fun x => push x (push u (push u (coreEnv M u)))⟩

theorem reflectOD {P : M.obj → Prop} (d : IU622.D (exactEnv M u) P)
    (e : ∀ y, P y ↔ y = x) : RelativeOD M u u x := by
  obtain ⟨φ,p⟩ := d
  obtain ⟨_,_,k,l⟩ := vCovers (M.pair x (M.pair u M.omega))
  obtain ⟨i,a,hi,g⟩ := vClosedExists k.1 φ
  have m := k.mono g.1 (g.1.1.1 _ hi) _ l
  have hx := g.1.trans _ m _ ((z.pair_spec ..).mpr (.inl rfl))
  have t := g.1.trans _ m _ ((z.pair_spec ..).mpr (.inr rfl))
  have hu := g.1.trans _ t _ ((z.pair_spec ..).mpr (.inl rfl))
  have hw := g.1.trans _ t _ ((z.pair_spec ..).mpr (.inr rfl))
  obtain ⟨n,f,s,hn,hf,ms,tail,view⟩ := corePrepared hu hw g.1.trans
  obtain ⟨b,hb⟩ := powerMaps M.omega a
  obtain ⟨v,hv,q⟩ := satisfies hb φ
  have eq (y r) (mr : M.Map r M.omega a)
      (l : stackView M r = (exactEnv M u).get y) :
      M.mem r v ↔ y = x := by
    have h (i) : M.mem (stackView M r i) a := (mr.2 _ (numMem M i)).1
    rw [q,and_iff_right ((hb _).mpr mr),←g.reflect h,l,p,e]
  refine ⟨_,_,_,_,_,_,_,g.1,hb,hv,hn,hf,fun y => ?_⟩
  constructor
  · rintro ⟨s',t,w,r,hs,ht,hw,hr,k,pt,pw,pr,hit⟩
    obtain rfl := k.unique tail hf ((hb _).mp hs) ms
    have mt := (hb _).mp ht
    have mw := (hb _).mp hw
    have mr := (hb _).mp hr
    apply (eq y r mr ?_).mp hit
    rw [pushView mr pr mw,pushView mw pw mt,pushView mt pt ms,view]
    rfl
  rintro rfl
  obtain ⟨t,mt,pt⟩ := prepend ms hu
  obtain ⟨w,mw,pw⟩ := prepend mt hu
  obtain ⟨r,mr,pr⟩ := prepend mw hx
  refine ⟨_,_,_,_,(hb _).mpr ms,(hb _).mpr mt,(hb _).mpr mw,(hb _).mpr mr,
    tail,pt,pw,pr,(eq _ r mr ?_).mpr rfl⟩
  rw [pushView mr pr mw,pushView mw pw mt,pushView mt pt ms,view]
  rfl

end IU611.L

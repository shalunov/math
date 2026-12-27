import IU611PureDefinitions

/-! Equivalence of two-parameter relative OD and ordinary one-parameter OD for the actual set of tagged ordinals. -/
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

def moreEnv (M : Sets.{u}) (u b r : M.obj) : IU622.Env M M.obj :=
  ⟨fun x => push x (push u (push b (push r (coreEnv M u))))⟩

def Frame.more (M : Sets.{u}) (u b r : M.obj) : Frame M M.obj :=
  ⟨moreEnv M u b r,⟨5,fun _ => rfl⟩,⟨6,fun _ => rfl⟩,⟨7,fun _ => rfl⟩,⟨4,fun _ => rfl⟩⟩

theorem reflectWithOrdinal (o : M.Ordinal r) {P : M.obj → Prop} (d : IU622.D (moreEnv M u b r) P)
    (e : ∀ y, P y ↔ y = x) : RelativeOD M u b x := by
  obtain ⟨φ,p⟩ := d
  obtain ⟨_,_,k,l⟩ := vCovers (M.pair x (M.pair u (M.pair b (M.pair r M.omega))))
  obtain ⟨i,a,hi,g⟩ := vClosedExists k.1 φ
  have m := k.mono g.1 (g.1.1.1 _ hi) _ l
  have hx := g.1.trans _ m _ ((z.pair_spec ..).mpr (.inl rfl))
  have t := g.1.trans _ m _ ((z.pair_spec ..).mpr (.inr rfl))
  have hu := g.1.trans _ t _ ((z.pair_spec ..).mpr (.inl rfl))
  have l₁ := g.1.trans _ t _ ((z.pair_spec ..).mpr (.inr rfl))
  have ha := g.1.trans _ l₁ _ ((z.pair_spec ..).mpr (.inl rfl))
  have l₂ := g.1.trans _ l₁ _ ((z.pair_spec ..).mpr (.inr rfl))
  have hr := g.1.trans _ l₂ _ ((z.pair_spec ..).mpr (.inl rfl))
  have hw := g.1.trans _ l₂ _ ((z.pair_spec ..).mpr (.inr rfl))
  obtain ⟨n,f,s,hn,hf,ms,tail,view⟩ := (corePrepared hu hw g.1.trans).cons hr o
  obtain ⟨B,hb⟩ := powerMaps M.omega a
  obtain ⟨v,hv,q⟩ := satisfies hb φ
  have eq (y R) (mr : M.Map R M.omega a)
      (l : stackView M R = (moreEnv M u b r).get y) :
      M.mem R v ↔ y = x := by
    have h (i) : M.mem (stackView M R i) a := (mr.2 _ (numMem M i)).1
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
  obtain ⟨t,mt,pt⟩ := prepend ms ha
  obtain ⟨w,mw,pw⟩ := prepend mt hu
  obtain ⟨r,mr,pr⟩ := prepend mw hx
  refine ⟨_,_,_,_,(hb _).mpr ms,(hb _).mpr mt,(hb _).mpr mw,(hb _).mpr mr,
    tail,pt,pw,pr,(eq _ r mr ?_).mpr rfl⟩
  rw [pushView mr pr mw,pushView mw pw mt,pushView mt pt ms,view]
  rfl

theorem replaceTag (hu : Ordinals M u) (hv : Ordinals M v) (tag : Tag M u v w) :
    RelativeOD M u v x ↔ RelativeOD M w w x := by
  constructor
  · intro h
    obtain ⟨i,oi,d⟩ := ordinalDecoding.mp h
    let P := fun y => ∃ a b, Ordinals M a ∧ Ordinals M b ∧ Tag M a b w ∧ EvalOD M a b i y
    let E := Frame.more M w w i
    have hw : Var E (fun _ => w) := ⟨1,fun _ => rfl⟩
    have hi : Var E (fun _ => i) := ⟨3,fun _ => rfl⟩
    have hy : Var E id := ⟨0,fun _ => rfl⟩
    have p : Pure E P := by
      unfold P Ordinals;repeat' first | apply Pure.tag | apply Pure.evalOD | pureStep
    apply reflectWithOrdinal oi p
    intro y
    constructor
    · rintro ⟨_,_,l,m,k,e⟩
      obtain ⟨rfl,rfl⟩ := tag.inj k hu hv l m
      exact e.functional d
    rintro rfl
    exact ⟨_,_,hu,hv,tag,d⟩
  intro h
  obtain ⟨i,oi,d⟩ := ordinalDecoding.mp h
  let P := fun y => ∃ q, Tag M u v q ∧ EvalOD M q q i y
  let E := Frame.more M u v i
  have hu₁ : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hv₁ : Var E (fun _ => v) := ⟨2,fun _ => rfl⟩
  have hi : Var E (fun _ => i) := ⟨3,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have p : Pure E P := by
    unfold P;repeat' first | apply Pure.tag | apply Pure.evalOD | pureStep
  apply reflectWithOrdinal oi p
  intro y
  constructor
  · rintro ⟨_,l,e⟩
    obtain rfl := tag.unique l
    exact e.functional d
  rintro rfl
  exact ⟨_,tag,d⟩

end IU611.L

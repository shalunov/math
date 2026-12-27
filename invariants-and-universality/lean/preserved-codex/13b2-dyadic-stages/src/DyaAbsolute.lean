import DyaCylinder
/-! Absolute finite clopen syntax. No claim about compiling all continuous
functions or numberings from any other coding system. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {B : ZFCModel.{0}} (e : Inclusion V B)

theorem transferAll {X : V.obj} {P : B.obj → Prop} {Q : V.obj → Prop}
    (h : ∀ x, P (e.j x) ↔ Q x) :
    (∀ z, B.mem z (e.j X) → P z) ↔ ∀ x, V.mem x X → Q x := by
  refine ⟨fun u x hx => (h x).mp (u _ ((e.mem _ _).mpr hx)),?_⟩
  intro u z hz
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
  exact (h x).mpr (u x hx)

theorem transferEx {X : V.obj} {P : B.obj → Prop} {Q : V.obj → Prop}
    (h : ∀ x, P (e.j x) ↔ Q x) :
    (∃ z, B.mem z (e.j X) ∧ P z) ↔ ∃ x, V.mem x X ∧ Q x := by
  constructor
  · rintro ⟨z,hz,t⟩
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    exact ⟨x,hx,(h x).mp t⟩
  · exact fun ⟨x,hx,t⟩ => ⟨_,(e.mem _ _).mpr hx,(h x).mpr t⟩

theorem transferSub (u v : V.obj) : B.sub (e.j u) (e.j v) ↔ V.sub u v :=
  transferAll e (fun _ => e.mem _ _)

theorem transferEq (u v : V.obj) : e.j u = e.j v ↔ u = v :=
  ⟨e.inj u v,congrArg e.j⟩

theorem transferTag (i k u v : V.obj) :
    e.j (tag V i k u v) = tag B (e.j i) (e.j k) (e.j u) (e.j v) := by
  unfold tag
  rw [e.ordered,e.ordered,e.ordered]

theorem transferRow (s i k u v : V.obj) :
    Row B (e.j s) (e.j i) (e.j k) (e.j u) (e.j v) ↔ Row V s i k u v := by
  unfold Row
  rw [← transferTag,e.mem]

theorem transferWord (x u k : V.obj) :
    MatchesWord B (e.j x) (e.j u) (e.j k) ↔ MatchesWord V x u k :=
  transferAll e (fun _ => iff_congr (e.mem _ _) (e.mem _ _))

macro "dyaLift" : tactic => `(tactic|
  repeat first | apply transferRow | apply transferWord | apply transferSub | apply transferEq
               | apply Inclusion.mem | apply Inclusion.graph | apply and_congr | apply imp_congr
               | apply not_congr | (apply transferEx; intro) | (apply transferAll; intro))

theorem transferTerm (o c s i k : V.obj) :
    Term B (e.j o) (e.j c) (e.j s) (e.j i) (e.j k) ↔ Term V o c s i k := by
  unfold Term
  dyaLift
  exact Iff.rfl

theorem transferStem (o c s : V.obj) :
    Stem B (e.j o) (e.j c) (e.j s) ↔ Stem V o c s := by
  unfold Stem
  repeat first | apply transferTerm | apply transferRow | apply Inclusion.mem | apply and_congr
               | apply imp_congr | (apply transferEx; intro) | (apply transferAll; intro)

theorem transferOut (o c s i x v : V.obj) :
    Out B (e.j o) (e.j c) (e.j s) (e.j i) (e.j x) (e.j v) ↔ Out V o c s i x v := by
  unfold Out
  dyaLift

theorem transferTags {T : V.obj} (h : Tags V V.omega (C V) T) :
    Tags B (e.j V.omega) (e.j (C V)) (e.j T) := by
  intro t
  constructor
  · intro u
    obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp u
    obtain ⟨i,k,a,b,p,q,d,f,rfl⟩ := (h z).mp hz
    exact ⟨_,_,_,_,(e.mem _ _).mpr p,(e.mem _ _).mpr q,(e.mem _ _).mpr d,(e.mem _ _).mpr f,
      transferTag e _ _ _ _⟩
  · rintro ⟨i,k,a,b,p,q,d,f,rfl⟩
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp p
    obtain ⟨l,hl,rfl⟩ := (e.members _ _).mp q
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp d
    obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp f
    rw [← transferTag,e.mem]
    exact (h _).mpr ⟨_,_,_,_,hj,hl,hx,hy,rfl⟩

theorem transferFamily {G : Set V.obj} (g : Generic (first V) G)
    {X K : V.obj} (h : Family V X K) :
    Family (Ext g) ((emb g).j X) ((emb g).j K) := by
  intro A
  constructor
  · intro m
    obtain ⟨Y,b,rfl⟩ := ((emb g).members _ _).mp m
    exact ⟨up_sub g ((h _).mp b).1,up_finite g ((h _).mp b).2⟩
  · rintro ⟨u,v⟩
    obtain ⟨Y,p,q,rfl⟩ := finite_old g u v
    exact ((emb g).mem _ _).mpr ((h _).mpr ⟨p,q⟩)

end IU13B2.Dyadic

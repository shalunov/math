import IU846MaskArray

/-! Category of internal sections, including an internal graph of the
complements of the dense open sections. No countable external choices. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L U x a n H g i : M}

open IU822Internal.DiagProb

def denseMaskHits (d : Data M) (g x a : M) :=
  ∀ i y, d.N i → E y d.C → flipAt d g i x y d.w → Data.rect a x y

theorem rectInterior (h : d.Inputs K) (ra : rel d.word d.word a)
    {y : M} (yc : E y d.C) (p : Data.rect a x y) :
    ∃ k, d.N k ∧ ∀ z, E z d.C → agrees z y k → Data.rect a x z := by
  obtain ⟨s,t,st,sx,ty⟩ := p
  obtain ⟨k,nk,ft⟩ := (apTyped ra st).2
  exact ⟨k,nk,fun z zc ag => ⟨s,t,st,sx,(prefixAgrees h yc ft ty zc).mpr ag⟩⟩

theorem denseSection (h : d.Inputs K) (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
    (ra : rel d.word d.word a) (many : denseMaskHits d g x a) :
    ∃ B, denseOpen B ∧ spec B (fun y => E y d.C ∧ Data.rect a x y) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨B,eb⟩ := (zf842 h.zf).sep d.C (fun y => Data.rect a x y) (by fm)
  have hb : ∀ y, IU822Internal.mem y B ↔ E y d.C ∧ Data.rect a x y :=
    fun y => (memDef y B).trans (eb y)
  refine ⟨B,⟨⟨?_,?_⟩,?_⟩,eb⟩
  · exact fun y yb => (binary822 h _).mpr ((hb y).mp yb).1
  · intro y yb
    obtain ⟨yc,hit⟩ := (hb y).mp yb
    obtain ⟨k,nk,inside⟩ := rectInterior h ra yc hit
    exact ⟨k,(nat822 h.zf _).mpr nk,fun z bz ag =>
      (hb _).mpr ⟨(binary822 h _).mp bz,inside z ((binary822 h _).mp bz) ag⟩⟩
  · intro r n br hn
    have nn := (nat822 h.zf _).mp hn
    obtain ⟨i,y,ni,yc,p,yr⟩ := denseMasks (x := x) h ig ((binary822 h _).mp br) nn
    obtain ⟨k,nk,inside⟩ := rectInterior h ra yc (many i y ni yc p)
    have full : ∀ z, IU822Internal.binary z → agrees z y k → IU822Internal.mem z B :=
      fun z bz ag => (hb z).mpr ⟨(binary822 h _).mp bz,inside z ((binary822 h _).mp bz) ag⟩
    have by' := (binary822 h _).mpr yc
    rcases (zf842 h.zf).tri nn nk with lt|eq|gt
    · exact ⟨y,k,by',(nat822 h.zf _).mpr nk,.inr ((memDef _ _).mpr lt),yr,full⟩
    · exact ⟨y,k,by',(nat822 h.zf _).mpr nk,.inl eq.symm,yr,full⟩
    · refine ⟨y,n,by',hn,.inl rfl,yr,fun z bz zy => full z bz (agrees_shorten zy ?_)⟩
      exact fun j jn => (memDef _ _).mpr
        ((zf842 h.zf).transNat nn _ gt j ((memDef _ _).mp jn))

def missed (d : Data M) (U x n A : M) :=
  ∀ y, IU842.e y A ↔ IU842.e y d.C ∧ ¬ ∃ a, IU842.G U n a ∧ Data.rect a x y

theorem missedExists (h : d.Inputs K) (U x n : M) :
    ∃! A, missed d U x n A := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨A,ha⟩ := (zf842 h.zf).sep d.C
    (fun y => ¬ ∃ a, IU842.G U n a ∧ Data.rect a x y) (by fm)
  exact ⟨A,ha,fun _ hb => h.zf.ext _ _ (fun _ => (hb _).trans (ha _).symm)⟩

theorem sectionComeager (h : d.Inputs K)
    (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
    (tu : d.test L U) (x : M)
    (hits : ∀ n a, ap U n a → denseMaskHits d g x a) :
    categoryRow d U x := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨D,ed⟩ := h.zf.power d.C
  obtain ⟨F,fF,eF⟩ := (zf842 h.zf).assign d.w (missed d U x) (by fm) (el D)
    (fun n _ => missedExists h _ _ n)
    (fun _ _ _ ha => (ed _).mpr (fun _ e => ((ha _).mp e).1))
  have seq : sequenceIn F D :=
    ⟨d.w,omega822 h.zf,(graph822 _ _ _).mpr (fn842.mp fF)⟩
  obtain ⟨B,eb⟩ := (zf842 h.zf).sep d.C
    (fun y => ∀ n a, IU842.G U n a → Data.rect a x y) (by fm)
  refine ⟨B,?_,fun y yb n a na _ => ((eb y).mp yb).2 n a na⟩
  apply IU822Internal.comeager_of_dense_open _ seq
  · intro n A nn na
    obtain ⟨_,ma⟩ := (eF _ _).mp ((app822 _ _ _).mp na)
    obtain ⟨a,⟨ra,ua⟩,_⟩ := tu.1.2 _ ((nat822 h.zf _).mp nn)
    obtain ⟨G,dg,eg⟩ := denseSection h ig ra (hits n a ua)
    refine ⟨G,dg,?_⟩
    intro y
    rw [memDef,memDef,binary822 h,eg]
    apply (ma y).trans
    constructor
    · exact fun yz => ⟨yz.1,fun e => yz.2 ⟨a,ua,e.2⟩⟩
    · rintro ⟨yc,neg⟩
      refine ⟨yc,?_⟩
      rintro ⟨b,ub,r⟩
      exact neg ⟨yc,apUnique tu.1 ub ua ▸ r⟩
  · intro y by' hy
    have yc := (binary822 h _).mp by'
    apply (memDef _ _).mpr
    refine (eb y).mpr ⟨yc,?_⟩
    intro n a na
    have nn := (apTyped tu.1.1 na).1
    obtain ⟨A,fa⟩ := fF.val nn
    by_contra miss
    apply hy n A ((nat822 h.zf _).mpr nn) ((app822 _ _ _).mpr fa)
    apply (memDef _ _).mpr
    refine (((eF _ _).mp fa).2 y).mpr ⟨yc,?_⟩
    rintro ⟨b,ub,r⟩
    exact miss (apUnique tu.1 ub na ▸ r)
  · exact fun y e => (binary822 h _).mpr ((eb y).mp ((memDef _ _).mp e)).1

end IU846.Dense

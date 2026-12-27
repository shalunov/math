import IU1772Locked
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! One enclosing ordinal, two ground powers, two copies of the resulting
row reservoir. Every stopped site is obtained by uniform Separation. -/
variable {n t e X Y : ZFSet.{u}}

def reservoir (X Y : ZFSet.{u}) := prod (prod X Y) (prod X Y)

def Labels (L V T E i n t e : ZFSet.{u}) :=
  n ∈ L ∧ t ∈ L ∧ e ∈ L ∧ pair i n ∈ V ∧ pair i t ∈ T ∧ pair i e ∈ E

def Admit (M L V T E i x : ZFSet.{u}) :=
  ∃ n ∈ L, ∃ t ∈ L, ∃ e ∈ L,
    pair i n ∈ V ∧ pair i t ∈ T ∧ pair i e ∈ E ∧ Prep M n t e x

def allowed (M D L V T E U : ZFSet.{u}) := pairSep (Admit M L V T E) D U

def Compare (M A i z : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, z = pair x y ∧ pair i x ∈ A ∧ pair i y ∈ A ∧ Stronger M x y

def leBank (M D A U : ZFSet.{u}) := pairSep (Compare M A) D (prod U U)

section
variable {B : Type (u+1)} {c : Env M B} {d k l m s w : B → ZFSet.{u}} (W : Space M)
include W

def admitTest (hl : Slot c d) (hv : Slot c k) (ht : Slot c l) (he : Slot c m)
    (hi : Slot c s) (hx : Slot c w) :
    Test c (fun v => Admit M (d v) (k v) (l v) (m v) (s v) (w v)) :=
  Test.someIn W hl (Test.someIn W hl.up (Test.someIn W hl.up.up
    ((Test.edge W hi.up.up.up Slot.new.up.up hv.up.up.up).and
    ((Test.edge W hi.up.up.up Slot.new.up ht.up.up.up).and
    ((Test.edge W hi.up.up.up Slot.new he.up.up.up).and
      (prepTest W Slot.new.up.up Slot.new.up Slot.new hx.up.up.up))))))

def compareTest (ha : Slot c d) (hi : Slot c k) (hz : Slot c l) :
    Test c (fun v => Compare M (d v) (k v) (l v)) :=
  ((Test.pairIs W Slot.new.up Slot.new hz.up.up).and
    ((Test.edge W hi.up.up Slot.new.up ha.up.up).and
    ((Test.edge W hi.up.up Slot.new ha.up.up).and
      (strongerTest W Slot.new.up Slot.new)))).ex.ex

theorem allowed_mem (hd : D ∈ M) (hl : L ∈ M) (hv : V ∈ M)
    (ht : T ∈ M) (he : E ∈ M) (hu : U ∈ M) :
    allowed M D L V T E U ∈ M := by
  have v := ((two ht he).cons hv).cons hl
  exact relation W hd hu v _ (admitTest W (parameter v 0).up.up (parameter v 1).up.up
    (parameter v 2).up.up (parameter v 3).up.up Slot.new.up Slot.new)

theorem leBank_mem (hd : D ∈ M) (ha : A ∈ M) (hu : U ∈ M) :
    leBank M D A U ∈ M := by
  have v := two ha hd
  exact relation W hd (W.prod hu hu) v _
    (compareTest W (parameter v 0).up.up Slot.new.up Slot.new)

theorem leBank_iff (hu : U ∈ M) (hi : i ∈ D) (hx : x ∈ U) (hy : y ∈ U) :
    AtLe (leBank M D A U) i x y ↔ pair i x ∈ A ∧ pair i y ∈ A ∧ Stronger M x y := by
  unfold AtLe leBank
  rw [rel_pair]
  constructor
  · rintro ⟨_,_,a,_,b,_,eq,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact k
  · exact fun h => ⟨hi,pair_mem_prod.mpr ⟨hx,hy⟩,_,W.down hu hx,_,W.down hu hy,rfl,h⟩

theorem buildBank (hd : D ∈ M) (hl : L ∈ M) (hv : V ∈ M)
    (ht : T ∈ M) (he : E ∈ M) (hu : U ∈ M) :
    let A := allowed M D L V T E U
    Bank M D U A (leBank M D A U) := by
  intro A
  have ha := allowed_mem W hd hl hv ht he hu
  refine ⟨W,hd,hu,ha,leBank_mem W hd ha hu,?_,?_⟩
  · intro i x hi hx a
    obtain ⟨n,_,t,_,e,_,_,_,_,p⟩ := (rel_pair.mp a).2.2
    exact (leBank_iff W hu hi hx hx).mpr ⟨a,a,p.refl⟩
  · intro i x y z hi hx hy hz a _ c h k
    exact (leBank_iff W hu hi hx hz).mpr ⟨a,c,((leBank_iff W hu hi hx hy).mp h).2.2.trans
      ((leBank_iff W hu hi hy hz).mp k).2.2⟩
end

/-- The input of the stopped product. There are no product, factor,
projection, preservation or graph witnesses among its fields. -/
structure Data (M D L V T E J X Y : ZFSet.{u}) : Prop where
  space : Space M
  dom : D ∈ M
  bound : L ∈ M
  ordinal : OrdinalSet L
  values : V ∈ M
  scale : Scale M D L V
  table : Table M D L V D T E J
  supports : Pow M L X
  incidences : Pow M (prod L L) Y

theorem prepare (W : Space M) (hd : D ∈ M) (hl : L ∈ M) (ho : OrdinalSet L)
    (hv : V ∈ M) (s : Scale M D L V) :
    ∃ T E J X Y, Data M D L V T E J X Y := by
  obtain ⟨T,E,J,t⟩ := W.tables hd hl ho hv s.1 hd
  obtain ⟨X,hx⟩ := W.power hl
  obtain ⟨Y,hy⟩ := W.power (W.prod hl hl)
  exact ⟨T,E,J,X,Y,W,hd,hl,ho,hv,s,t,hx,hy⟩

theorem Tier.enclosed {c a f : ZFSet.{u}} (h : Tier M e t c a f)
    (ho : OrdinalSet L) (he : e ∈ L) (ht : t ∈ L)
    (hx : Pow M L X) (hy : Pow M (prod L L) Y) (ha : a ∈ M) (hf : f ∈ M) :
    pair a f ∈ prod X Y := by
  have sub : a ⊆ L := fun i hi => ho.1 _ he i (h.1 hi)
  refine pair_mem_prod.mpr ⟨(hx.2 a).mpr ⟨ha,sub⟩,(hy.2 f).mpr ⟨hf,?_⟩⟩
  intro z hz
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h.2.1 hz)
  exact pair_mem_prod.mpr ⟨sub hi,ho.1 _ ht _ hy⟩

namespace Data
variable (d : Data M D L V T E J X Y)
include d

theorem labels (hi : i ∈ D) : ∃ n t e, Labels L V T E i n t e := by
  obtain ⟨n,hn,_⟩ := d.scale.1.1.2 i hi
  obtain ⟨t,ht,_⟩ := d.table.tau.2.1.2 i hi
  obtain ⟨e,he,_⟩ := d.table.eta.2.1.2 i hi
  exact ⟨n,t,e,(pair_mem_prod.mp (d.scale.1.1.1 hn)).2,
    (pair_mem_prod.mp (d.table.tau.2.1.1 ht)).2,(pair_mem_prod.mp (d.table.eta.2.1.1 he)).2,
    hn,ht,he⟩

theorem true_labels (hi : i ∈ D) (h : Labels L V T E i n t e) :
    D ∈ n ∧ Regular M n ∧ Next M n t ∧ Next M t e := by
  obtain ⟨hn,ht,he,v,k,l⟩ := h
  obtain ⟨u,r⟩ := d.scale.1.2.1 i hi n hn v
  exact ⟨u,r,(d.table.tau.2.2 i hi n hn v t ht).mp k,(d.table.eta.2.2 i hi t ht k e he).mp l⟩

theorem admit_iff (hi : i ∈ D) (h : Labels L V T E i n t e) :
    Admit M L V T E i x ↔ Prep M n t e x := by
  obtain ⟨hn,ht,he,v,k,l⟩ := h
  refine ⟨?_,fun p => ⟨_,hn,_,ht,_,he,v,k,l,p⟩⟩
  rintro ⟨a,_,b,_,c,_,m,s,w,p⟩
  rwa [(d.scale.1.1.2 _ hi).unique v m,(d.table.tau.2.1.2 _ hi).unique k s,
    (d.table.eta.2.1.2 _ hi).unique l w]

theorem enclosed (h : Admit M L V T E i x) : x ∈ reservoir X Y := by
  obtain ⟨n,_,t,ht,e,he,_,_,_,a,ha,f,hf,b,hb,g,hg,rfl,up,lo,_⟩ := h
  exact pair_mem_prod.mpr ⟨up.enclosed d.ordinal he ht d.supports d.incidences ha hf,
    lo.enclosed d.ordinal he ht d.supports d.incidences hb hg⟩

theorem res : reservoir X Y ∈ M :=
  d.space.prod (d.space.prod d.supports.1 d.incidences.1)
    (d.space.prod d.supports.1 d.incidences.1)

abbrev choices (M D L V T E X Y : ZFSet.{u}) := allowed M D L V T E (reservoir X Y)
abbrev ordering (M D L V T E X Y : ZFSet.{u}) :=
  leBank M D (choices M D L V T E X Y) (reservoir X Y)

theorem bank : Bank M D (reservoir X Y) (choices M D L V T E X Y) (ordering M D L V T E X Y) :=
  buildBank d.space d.dom d.bound d.values d.table.tau.1 d.table.eta.1 d.res

theorem choice_iff (hi : i ∈ D) (h : Labels L V T E i n t e) :
    pair i x ∈ choices M D L V T E X Y ↔ Prep M n t e x :=
  rel_pair.trans ⟨fun k => (d.admit_iff hi h).mp k.2.2,
    fun p => let k := (d.admit_iff hi h).mpr p; ⟨hi,d.enclosed k,k⟩⟩

theorem site_iff (hi : i ∈ D) (h : Labels L V T E i n t e) :
    x ∈ (d.bank.site hi).carrier ↔ Prep M n t e x :=
  fiber_iff.trans ⟨fun k => (d.choice_iff hi h).mp k.2,fun p =>
    ⟨d.enclosed ((d.admit_iff hi h).mpr p),(d.choice_iff hi h).mpr p⟩⟩

theorem order_iff (hi : i ∈ D) (h : Labels L V T E i n t e) :
    pair x y ∈ (d.bank.site hi).orderCode ↔ Prep M n t e x ∧ Prep M n t e y ∧ Stronger M x y := by
  refine rel_pair.trans ?_
  constructor
  · rintro ⟨hx,hy,k⟩
    exact ⟨(d.site_iff hi h).mp hx,(d.site_iff hi h).mp hy,
      ((leBank_iff d.space d.res hi (fiber_iff.mp hx).1 (fiber_iff.mp hy).1).mp k).2.2⟩
  · rintro ⟨p,q,s⟩
    have a := (d.site_iff hi h).mpr p
    have b := (d.site_iff hi h).mpr q
    have l := fiber_iff.mp a
    have r := fiber_iff.mp b
    exact ⟨a,b,(leBank_iff d.space d.res hi l.1 r.1).mpr ⟨l.2,r.2,s⟩⟩

end Data

end MixedBV.Ground.Relative.Native
end

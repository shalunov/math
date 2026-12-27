import IU11122Roster

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

def Shifted (V : ZFCModel.{0}) (ρ u T i v : V.obj) :=
  ∃ e z, V.atPair T i e ∧ V.mem z e ∧ Moved V ρ u z v

def Translation (V : ZFCModel.{0}) (ρ u T w t : V.obj) :=
  OnSlots V ρ u w ∧ ∀ i v, V.atPair t i v ↔ V.Map v w V.two ∧ Shifted V ρ u T i v

theorem dTranslation (V : ZFCModel.{0}) (ρ u T w t : Nat) :
    V.D (fun z => Translation V (z ρ) (z u) (z T) (z w) (z t)) := by
  unfold Translation OnSlots Shifted Moved
  apply D.both
  · int16410
  apply D.every; apply D.every; apply D.iff (D.atPair V (t+1+1) 1 0)
  apply D.both (liftgraph (tIndex V 0) (tIndex V (w+1+1)) (tTwo V))
  int16410

theorem flatten (ofst : Offsets V k s J l ρ) (fin : FiniteSubset V.toSets u s)
    (mt : V.Map T m X) (mm : V.mem m V.omega) (ne : m ≠ V.empty) :
    ∃ w t, Letter V J m w t ∧ Translation V ρ u T w t := by
  have mp := ofst.2.1
  obtain ⟨w,⟨a,ma,ia,oa⟩,hw⟩ := bij_image mp (offsets_inj ofst) fin.1
  obtain ⟨g,mg,ig,_⟩ := inverse ma ia oa
  have fw := finite_of_bound (V := V) ⟨_,mg,ig⟩ fin.2
  have slots : OnSlots V ρ u w := by
    intro v
    rw [hw]
    exact ⟨fun ⟨i,mi,eq⟩ => ⟨i,mi,eq ▸ (mp.2 _ (fin.1 _ mi)).2⟩,
      fun ⟨i,mi,ea⟩ => ⟨i,mi,map_at mp ea⟩⟩
  have sub : V.sub w J := by
    intro v mv
    obtain ⟨_,_,e⟩ := (slots v).mp mv
    exact (pair_domain mp e).2
  obtain ⟨B,mb⟩ := V.map_space w V.two
  obtain ⟨t,ht⟩ := V.relate m B (push ρ (push u (V.env T)))
    (fun z => Shifted V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold Shifted Moved; int16410)
  refine ⟨w,t,⟨mm,ne,⟨sub,fw⟩,?_⟩,slots,?_⟩
  · intro z mz
    obtain ⟨i,v,mi,mv,eq⟩ := ht.1 _ mz
    exact ⟨_,_,mi,(mb _).mp mv,eq⟩
  intro i v
  constructor
  · intro e
    obtain ⟨j,a,mj,ma,eq⟩ := ht.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨(mb _).mp ma,(ht.2 _ _ mj ma).mp e⟩
  · rintro ⟨mv,h⟩
    have ⟨_,_,e,_⟩ := h
    exact (ht.2 _ _ (pair_domain mt e).1 ((mb _).mpr mv)).mpr h

def Digit (V : ZFCModel.{0}) (L e n m w t : V.obj) :=
  ∃ a, V.atPair e n a ∧ V.atPair L a (V.ordered m (V.ordered w t))

theorem dDigit (V : ZFCModel.{0}) (L e n m w t : Nat) :
    V.D (fun z => Digit V (z L) (z e) (z n) (z m) (z w) (z t)) := by
  unfold Digit
  treeCode V

theorem digit_unique {m' w' t' : V.obj} (ml : V.Map L V.omega A) (ec : V.Map e V.omega V.omega)
    (h : Digit V L e n m w t) (g : Digit V L e n m' w' t') : m = m' ∧ w = w' ∧ t = t' := by
  obtain ⟨_,ea,la⟩ := h
  obtain ⟨_,eb,lb⟩ := g
  exact decode_unique ml ec ea eb la lb

theorem decode_letter (lx : Lexicon V J A L) (ec : V.Map e V.omega V.omega)
    (mn : V.mem n V.omega) : ∃ m w t, Digit V L e n m w t ∧ Letter V J m w t := by
  obtain ⟨ma,ea⟩ := ec.2 _ mn
  obtain ⟨mb,eb⟩ := lx.2.1.2 _ ma
  obtain ⟨m,w,t,eq,letter⟩ := lx.1.2.2 _ mb
  exact ⟨m,w,t,⟨_,ea,eq ▸ eb⟩,letter⟩

end
end IU11122

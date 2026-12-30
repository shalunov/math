import IU13BNativeRule5DeriveTower

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


def unarySeed (V : ZFCModel.{0}) (x : V.obj) := V.singleton (V.ordered V.empty x)
def binarySeed (V : ZFCModel.{0}) (x y : V.obj) :=
  V.pair (V.ordered V.empty x) (V.ordered V.one y)

theorem zero_ne_one (V : ZFCModel.{0}) : V.empty ≠ V.one := by
  intro eq
  have z : V.mem V.empty V.one := at_top V V.empty
  rw [← eq] at z
  exact V.laws.empty_spec _ z

theorem unary_entry (V : ZFCModel.{0}) (x : V.obj) :
    V.atPair (unarySeed V x) V.empty x :=
  (V.laws.pair_spec _ _ _).mpr (.inl rfl)

theorem binary_entries (V : ZFCModel.{0}) (x y : V.obj) :
    V.atPair (binarySeed V x y) V.empty x ∧ V.atPair (binarySeed V x y) V.one y :=
  ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem unary_in_stock {A S x : V.obj} (stock : SupportStock V V.one A S) (xa : V.mem x A) :
    V.mem (unarySeed V x) S := by
  apply (stock _).mpr
  constructor
  · intro p pp
    exact ⟨V.empty,x,at_top _ _,xa,((V.laws.pair_spec _ _ _).mp pp).elim id id⟩
  · intro i ii
    have eq := ((V.mem_succ _ _).mp ii).resolve_left (V.laws.empty_spec _)
    subst i
    refine ⟨x,xa,unary_entry V x,?_⟩
    intro y _ p
    exact (ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp p).elim id id)).2

theorem binary_in_stock {A S x y : V.obj} (stock : SupportStock V V.two A S)
    (xa : V.mem x A) (ya : V.mem y A) : V.mem (binarySeed V x y) S := by
  apply (stock _).mpr
  constructor
  · intro p pp
    rcases (V.laws.pair_spec _ _ _).mp pp with e|e
    · exact ⟨V.empty,x,below_top (at_top _ _),xa,e⟩
    · exact ⟨V.one,y,at_top _ _,ya,e⟩
  · intro i ii
    rcases (V.mem_succ _ _).mp ii with io|rfl
    · have eq := ((V.mem_succ _ _).mp io).resolve_left (V.laws.empty_spec _)
      subst i
      refine ⟨x,xa,(binary_entries V x y).1,?_⟩
      intro a _ p
      rcases (V.laws.pair_spec _ _ _).mp p with eq|eq
      · exact (ordered_inj eq).2
      · exact (zero_ne_one V (ordered_inj eq).1).elim
    · refine ⟨y,ya,(binary_entries V x y).2,?_⟩
      intro a _ p
      rcases (V.laws.pair_spec _ _ _).mp p with eq|eq
      · exact (zero_ne_one V (ordered_inj eq).1.symm).elim
      · exact (ordered_inj eq).2

theorem make_unary_seeds {A S : V.obj} (stock : SupportStock V V.one A S) :
    ∃ J, V.Map J A S ∧ ∀ x, V.mem x A → V.app J x = unarySeed V x := by
  obtain ⟨R,r⟩ := V.relate A S (V.env V.empty) (fun s =>
    ∃ p, p = V.ordered (s 2) (s 0) ∧ s 1 = V.pair p p) (by sets16410)
  change V.Rel A S R (fun x z => ∃ p, p = V.ordered V.empty x ∧ z = V.pair p p) at r
  obtain ⟨J,j,read⟩ := select r (fun x xa => ⟨_,unary_in_stock stock xa,_,rfl,rfl⟩)
  refine ⟨J,j,?_⟩
  intro x xa
  obtain ⟨_,rfl,eq⟩ := read _ xa
  exact eq

theorem make_binary_seeds {A S D : V.obj} (stock : SupportStock V V.two A S)
    (prod : V.Product A A D) :
    ∃ J, V.Map J D S ∧ ∀ x y, V.mem x A → V.mem y A →
      V.app J (V.ordered x y) = binarySeed V x y := by
  obtain ⟨R,r⟩ := V.relate D S (push V.empty (V.env V.one)) (fun s =>
    ∃ x y p q, s 0 = V.ordered x y ∧ p = V.ordered (s 2) x ∧ q = V.ordered (s 3) y ∧
      s 1 = V.pair p q) (by sets16410)
  change V.Rel D S R (fun t z => ∃ x y p q, t = V.ordered x y ∧ p = V.ordered V.empty x ∧
    q = V.ordered V.one y ∧ z = V.pair p q) at r
  obtain ⟨J,j,read⟩ := select r (by
    intro t td
    obtain ⟨x,y,xa,ya,rfl⟩ := (prod _).mp td
    exact ⟨_,binary_in_stock stock xa ya,x,y,_,_,rfl,rfl,rfl,rfl⟩)
  refine ⟨J,j,?_⟩
  intro x y xa ya
  obtain ⟨a,b,p,q,eq,rfl,rfl,r⟩ := read _ ((prod _).mpr ⟨x,y,xa,ya,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact r

end IU13B1.RankClock.Rule5

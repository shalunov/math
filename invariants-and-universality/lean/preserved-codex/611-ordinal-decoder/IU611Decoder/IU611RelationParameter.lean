import IU611BorelOrdinalSet

/-! The actual relation on Cantor space as an ordinal-set-coded payoff,
using one internal natural per pair of bits. The pairing is fixed and
requires no parameter chosen for the relation. -/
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

variable {u x' y' : M.obj}

def Digit (M : Sets.{u}) (x y t : M.obj) :=
  (y = M.empty ∧ t = x) ∨ (y = M.one ∧ ∃ k, k = M.succ x ∧ t = M.succ k)

def Zip (M : Sets.{u}) (x y w : M.obj) :=
  Baire M w ∧ ∀ i p q v, M.atPair x i p → M.atPair y i q → M.atPair w i v → Digit M p q v

theorem bitCases (h : M.mem y M.two) : y = M.empty ∨ y = M.one := by
  rcases succMem.mp h with h|e
  · exact .inl ((succMem.mp h).resolve_left (z.empty_spec _))
  exact .inr e

theorem digitOutside (x : M.obj) : ¬ M.mem (M.succ (M.succ x)) M.two := by
  intro h
  rcases bitCases h with p|p
  · exact nonzero _ p
  have l : M.mem (M.succ x) M.one :=
    Eq.mp (congrArg (M.mem (M.succ x)) p) (succMem.mpr (.inr rfl))
  exact nonzero x ((succMem.mp l).resolve_left (z.empty_spec _))

theorem Digit.unique (h : Digit M x y i) (k : Digit M x y j) : i = j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩ <;> rcases k with ⟨e,rfl⟩|⟨e,_,rfl,rfl⟩
  · rfl
  · exact (nonzero _ e.symm).elim
  · exact (nonzero _ e).elim
  rfl

theorem Digit.inj (h : Digit M x y i) (g : Digit M x' y' i)
    (hx : M.mem x M.two) (hx' : M.mem x' M.two) : x = x' ∧ y = y' := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩ <;> rcases g with ⟨rfl,e⟩|⟨rfl,_,rfl,e⟩
  · exact ⟨e,rfl⟩
  · exact (digitOutside _ (e ▸ hx)).elim
  · exact (digitOutside _ (e.symm ▸ hx')).elim
  have h₁ := twoSub M _ hx
  have h₂ := twoSub M _ hx'
  exact ⟨succEq h₁ h₂ (succEq (z.infinity.1.2 _ h₁) (z.infinity.1.2 _ h₂) e),rfl⟩

theorem D.zip {x y w : α → M.obj} (hx : E.V x) (hy : E.V y) (hw : E.V w) :
    D E (fun t => Zip M (x t) (y t) (w t)) := by
  unfold Zip Baire Digit;fo

theorem zipExists (hx : M.Map x M.omega M.two) (hy : M.Map y M.omega M.two) :
    ∃ w, Zip M x y w := by
  let R := fun i v => ∃ p q, M.atPair x i p ∧ M.atPair y i q ∧ Digit M p q v
  have dr : DefRel M R := by apply D.binary;unfold R Digit;fo
  have ex (i) (hi : M.mem i M.omega) : ∃ v, M.mem v M.omega ∧ R i v := by
    have o := twoSub M _ (hx.2 _ hi).1
    rcases bitCases (hy.2 _ hi).1 with l|l
    · exact ⟨_,o,_,_,(hx.2 _ hi).2,(hy.2 _ hi).2,.inl ⟨l,rfl⟩⟩
    exact ⟨_,z.infinity.1.2 _ (z.infinity.1.2 _ o),_,_,(hx.2 _ hi).2,(hy.2 _ hi).2,
      .inr ⟨l,_,rfl,rfl⟩⟩
  have norm {i v} (h : R i v) : Digit M (M.app x i) (M.app y i) v := by
    obtain ⟨_,_,p,q,k⟩ := h
    rwa [←(val (graph hx) p).2,←(val (graph hy) q).2]
  obtain ⟨w,m,e⟩ := makeGraph dr ex (fun _ _ _ _ _ _ l k => (norm l).unique (norm k))
  refine ⟨_,m,fun i p q v l k r => ?_⟩
  rw [(val (graph hx) l).2,(val (graph hy) k).2,(val (graph m) r).2]
  exact norm (e _ (val (graph m) r).1)

theorem Zip.inj (h : Zip M x y w) (g : Zip M x' y' w)
    (hx : M.Map x M.omega M.two) (hy : M.Map y M.omega M.two)
    (hx' : M.Map x' M.omega M.two) (hy' : M.Map y' M.omega M.two) :
    x = x' ∧ y = y' := by
  have eq (i) (hi : M.mem i M.omega) :=
    (h.2 i _ _ _ (hx.2 _ hi).2 (hy.2 _ hi).2 (h.1.2 _ hi).2).inj
      (g.2 i _ _ _ (hx'.2 _ hi).2 (hy'.2 _ hi).2 (h.1.2 _ hi).2)
      (hx.2 _ hi).1 (hx'.2 _ hi).1
  exact ⟨graphExt (graph hx) (graph hx') (fun _ hi => (eq _ hi).1),
    graphExt (graph hy) (graph hy') (fun _ hi => (eq _ hi).2)⟩

def RelationParameter (M : Sets.{u}) (c r u : M.obj) :=
  Ordinals M u ∧ ∀ x y, M.mem x c → M.mem y c →
    ∀ w, Zip M x y w → (Accepts M u w ↔ M.atPair r x y)

theorem relationParameter (ad : ADPlus M) (hc : Cantor M c) (r : M.obj) :
    ∃ u, RelationParameter M c r u := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨a,ha⟩ := separate b
    (P:=fun w => ∃ x y, M.mem x c ∧ M.mem y c ∧ Zip M x y w ∧ M.atPair r x y)
    (by repeat' first | apply D.zip | foStep)
  obtain ⟨u,ou,h⟩ := borelOrdinalSet ad (a:=a) (fun x hx => (hb _).mp ((ha _).mp hx).1)
  refine ⟨_,ou,fun x y hx hy w zw => ?_⟩
  rw [h _ zw.1,ha,and_iff_right ((hb _).mpr zw.1)]
  constructor
  · rintro ⟨_,_,p,q,g,k⟩
    obtain ⟨rfl,rfl⟩ := zw.inj g ((hc _).mp hx) ((hc _).mp hy) ((hc _).mp p) ((hc _).mp q)
    exact k
  exact fun e => ⟨_,_,hx,hy,zw,e⟩

end IU611.L

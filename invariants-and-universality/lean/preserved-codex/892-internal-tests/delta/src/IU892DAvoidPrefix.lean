import IU892DAvoidLift

/-! The last category quantifier of an actual prefix. The unary read
uses the child tuple as its value, so the accepted event at each
position is exactly the original test on that extended tuple. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R : M}

namespace Avoid

def ChildTable (t n c : M) : Prop :=
  ∀ x y r, MapTo x n c → y ∈ₘ c → (HasBoth t x y r ↔ Child r x n y c)

theorem child_table (Z : ZF M) (n c : M) : ∃ t, ChildTable t n c := by
  obtain ⟨m,hm⟩ := Z.succ n
  obtain ⟨H,hH⟩ := Z.maps n c
  obtain ⟨K,hK⟩ := Z.maps m c
  obtain ⟨p,hp⟩ := Z.product H c
  obtain ⟨q,hq⟩ := Z.product p K
  obtain ⟨t,_,ht⟩ := Z.relation hq (fun e => ∃ x y, OP (e fstV) x y ∧
    Child (e sndV) x (e (par n)) y (e (par c)))
    (by apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.Child)
  change ∀ a r, Get t a r ↔ a ∈ₘ p ∧ r ∈ₘ K ∧ ∃ x y, OP a x y ∧ Child r x n y c at ht
  refine ⟨t,fun x y r hx hy => ?_⟩
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨_,_,x',y',ha',h'⟩ := (ht a r).mp h
    obtain ⟨rfl,rfl⟩ := ha.inj ha'
    exact h'
  · intro h
    obtain ⟨k,hk,hr,_⟩ := id h
    have e := BM.succ_eq Z hk hm
    subst k
    obtain ⟨a,ha⟩ := Z.op x y
    exact ⟨a,ha,(ht a r).mpr ⟨hp.get ((hH x).mpr hx) hy ha,(hK r).mpr hr,x,y,ha,h⟩⟩

theorem child_section (ht : ChildTable t n c) (hx : MapTo x n c) (hz : EmptySet z)
    (hU : Cylinder U s c) (hb : TestSection b z t u E x U) :
    ∀ y, y ∈ₘ b ↔ y ∈ₘ U ∧ ∃ r, Child r x n y c ∧ r ∈ₘ E := by
  intro y
  rw [hb y]
  constructor
  · rintro ⟨hy,r,hr,⟨_,he⟩|⟨h,_⟩⟩
    · exact ⟨hy,r,(ht x y r hx ((hU y).mp hy).1).mp hr,he⟩
    · exact (h hz).elim
  · rintro ⟨hy,r,hr,he⟩
    exact ⟨hy,r,(ht x y r hx ((hU y).mp hy).1).mpr hr,.inl ⟨hz,he⟩⟩

theorem good_prefix (Z : ZF M) (hP : Prefix P m c w) (hm : Succ m n)
    (hq : Get P n q) (hem : EmptySet q) (ht : ChildTable t n c) (hx : MapTo x n c)
    (step : Step P G x n c w) (hlim : ∀ r, MapTo r m c → r ∈ₘ G → LimitAt A r w) :
    ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e →
      ∃ r, HasBoth t x y r ∧ LimitAt A r w := by
  obtain ⟨q',e,hq',he,hsmall⟩ := step
  have eq := hP.2.1.2.2 _ _ _ hq' hq
  subst q'
  have hme := (hsmall.resolve_right (fun h => h.1 hem)).2
  refine ⟨e,hme,fun y hy hne => ?_⟩
  have hit : ∃ r, Child r x n y c ∧ r ∈ₘ G := by
    by_contra h
    exact hne ((he y).mpr ⟨hy,h⟩)
  obtain ⟨r,hr,hrg⟩ := hit
  obtain ⟨k,hk,hmap,_⟩ := id hr
  have ek := BM.succ_eq Z hk hm
  subst k
  exact ⟨r,(ht x y r hx hy).mpr hr,hlim r hmap hrg⟩

#check child_table
#check child_section
#check good_prefix
#print axioms child_table
#print axioms child_section
#print axioms good_prefix
end Avoid

/-- At every good prefix the transformed bank satisfies all the fraction
limits. No exceptional points or sections are supplied as hypotheses. -/
theorem ReadBank.category_prefix (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P m c w) (hm : Succ m n)
    (hq : Get P n q) (hem : EmptySet q) (hA : BankAt A w)
    (hs : Word s w) (hU : Cylinder U s c) (hz : EmptySet z)
    (ht : Avoid.ChildTable t n c) (hH : PowerOf H n c)
    (read : ReadBank A B z t u U H c w) (hx : MapTo x n c)
    (step : Step P G x n c w) (hlim : ∀ r, MapTo r m c → r ∈ₘ G → LimitAt A r w) :
    LimitAt B x w :=
  read.category_limit Z hw ad hc hA hs hU hz ((hH x).mpr hx)
    (Avoid.good_prefix Z hP hm hq hem ht hx step hlim)

/-- The old quantifier order is retained on the first n coordinates.
The full graph P supplies the original tags at these same coordinates. -/
theorem ReadBank.category_limiting (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P m c w) (hm : Succ m n)
    (hq : Get P n q) (hem : EmptySet q) (hA : BankAt A w)
    (hs : Word s w) (hU : Cylinder U s c) (hz : EmptySet z)
    (ht : Avoid.ChildTable t n c) (hH : PowerOf H n c)
    (read : ReadBank A B z t u U H c w) (hlim : Limiting P m A c w) :
    Limiting P n B c w := by
  obtain ⟨G,hG,hend⟩ := hlim
  have hn := hw.closed Z hP.1 n (BM.succ_hit hm)
  obtain ⟨d,hD⟩ := Z.lastStep P G n c w
  have hlarge := (large_succ Z hw hn hm hD).mp hG
  obtain ⟨L,hL⟩ := Z.cut H (fun e => LimitAt (e (param B)) (e arg) (e (param w)))
    (by apply D.LimitAt)
  change ∀ x, x ∈ₘ L ↔ x ∈ₘ H ∧ LimitAt B x w at hL
  have he (x : M) (hx : MapTo x n c) : x ∈ₘ L ↔ LimitAt B x w :=
    (hL x).trans ⟨And.right,fun h => ⟨(hH x).mpr hx,h⟩⟩
  refine ⟨L,large_mono Z hw hn hlarge ?_,he⟩
  intro x hx hd
  exact (he x hx).mpr (read.category_prefix Z hw ad hc hP hm hq hem hA hs hU hz ht hH hx
    ((hD x hx).mp hd) (fun r hr => (hend r hr).mp))

/-- Construct the actual transformed bank for one cylinder and prove
the fraction hypothesis for the shorter prefix. -/
theorem category_last_fraction (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P m c w) (hm : Succ m n)
    (hq : Get P n q) (hem : EmptySet q) (hA : BankAt A w)
    (hs : Word s w) (hU : Cylinder U s c) (hlim : Limiting P m A c w) :
    ∃ z t H B, EmptySet z ∧ Avoid.ChildTable t n c ∧ PowerOf H n c ∧
      BankAt B w ∧ ReadBank A B z t z U H c w ∧ Limiting P n B c w := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨t,ht⟩ := Avoid.child_table Z n c
  obtain ⟨H,hH⟩ := Z.maps n c
  obtain ⟨B,hB,hread⟩ := read_bank Z hw hA z t z U H c
  exact ⟨z,t,H,B,hz,ht,hH,hB,hread,
    hread.category_limiting Z hw ad hc hP hm hq hem hA hs hU hz ht hH hlim⟩

#check ReadBank.category_prefix
#check ReadBank.category_limiting
#check category_last_fraction
#print axioms ReadBank.category_prefix
#print axioms ReadBank.category_limiting
#print axioms category_last_fraction
end IU.SmallTests

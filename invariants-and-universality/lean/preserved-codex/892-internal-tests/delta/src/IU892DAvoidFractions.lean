import IU892DAvoidCard
import IU892DMeasureHull

/-! Increasing the actual set of accepting positions preserves each
strict rational lower bound. The list length is unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q : M}

/-- Apply the injection of numerators to the first coordinate of the
right cross product. Its second coordinate remains unchanged. -/
theorem RatLess.numerator_injection (Z : ZF M) (h : RatLess n d r b)
    (hf : MapTo f r s) (hfi : InjectiveOn f) : RatLess n d s b := by
  obtain ⟨p,q,hp,hq,hsm⟩ := h
  obtain ⟨v,hv⟩ := Z.product s d
  obtain ⟨g,hg,he⟩ := Z.makeMap q v (fun e => ∃ i j k, OP (e fstV) i j ∧
    Get (e (par f)) i k ∧ OP (e sndV) k j)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.OP
        apply D.conj; apply D.Get; apply D.OP) (by
      intro x hx
      obtain ⟨i,j,hi,hj,hx⟩ := (hq x).mp hx
      obtain ⟨k,hk⟩ := hf.total hi
      obtain ⟨y,hy⟩ := Z.op k j
      refine ⟨y,⟨hv.get (hf.range hk) hj hy,i,j,k,hx,hk,hy⟩,?_⟩
      rintro y' ⟨_,i',j',k',hx',hk',hy'⟩
      obtain ⟨rfl,rfl⟩ := hx.inj hx'
      have e := hf.single hk' hk
      subst k'
      exact Z.uniqOp hy' hy)
  change ∀ x y, Get g x y → ∃ i j k, OP x i j ∧ Get f i k ∧ OP y k j at he
  refine ⟨p,v,hp,hv,hsm.target_injection Z hg ?_⟩
  intro x x' y hx hx'
  obtain ⟨i,j,k,hx,hk,hy⟩ := he _ _ hx
  obtain ⟨i',j',k',hx',hk',hy'⟩ := he _ _ hx'
  obtain ⟨rfl,rfl⟩ := hy.inj hy'
  have e := hfi _ _ _ hk' hk
  subst i'
  exact Z.uniqOp hx hx'

theorem Above.of_positions (Z : ZF M) (hw : Omega w) (h : Above s x n d w)
    (hb : b ∈ₘ w) (hs : Graph s b) (hl : Graph l b)
    (incl : ∀ i E, Get s i E → x ∈ₘ E → ∃ a, Get l i a ∧ y ∈ₘ a) : Above l y n d w := by
  obtain ⟨a,r,b',hs',ha,_,hc,hlt⟩ := h
  have eq := hs'.dom_eq Z hs
  subst b'
  obtain ⟨a',ha'⟩ := Z.cut b (fun e => ∃ v, Get (e (param l)) (e arg) v ∧ e (param y) ∈ₘ v)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  have accept : Accepting a' l y :=
    fun i => (ha' i).trans ⟨And.right,fun h => ⟨by obtain ⟨_,e,_⟩ := h; exact hl.domain e,h⟩⟩
  have sub : Sub a a' := by
    intro i hi
    obtain ⟨E,hE,hx⟩ := (ha i).mp hi
    exact (accept i).mpr (incl i E hE hx)
  obtain ⟨r',hr',hc'⟩ := Avoid.card_subset Z hw hb (a := a') (fun i hi => ((ha' i).mp hi).1)
  obtain ⟨f,hf,hfi⟩ := Avoid.card_injection Z hc hc' sub
  exact ⟨a',r',b,hl,accept,hr',hc',hlt.numerator_injection Z hf hfi⟩

/-- For each budget in B allow a fixed original budget in A, as when
indices are divided into groups. Every level and position is retained. -/
theorem LimitAt.of_group_positions (Z : ZF M) (hw : Omega w) (h : LimitAt A x w)
    (incl : ∀ j, j ∈ₘ w → ∃ j', j' ∈ₘ w ∧ ∀ k s, ListAt A j' k s →
      ∃ l b, ListAt B j k l ∧ b ∈ₘ w ∧ Graph s b ∧ Graph l b ∧
        ∀ i E, Get s i E → x ∈ₘ E → ∃ a, Get l i a ∧ y ∈ₘ a) : LimitAt B y w := by
  intro j n d hj hq hlt
  obtain ⟨j',hj',hinc⟩ := incl j hj
  obtain ⟨k,hk,he⟩ := h j' n d hj' hq hlt
  refine ⟨k,hk,fun m hm hkm => ?_⟩
  obtain ⟨s,hs,hab⟩ := he m hm hkm
  obtain ⟨l,b,hl,hb,gs,gl,hi⟩ := hinc m s hs
  exact ⟨l,hl,hab.of_positions Z hw hb gs gl hi⟩

theorem LimitAt.of_positions (Z : ZF M) (hw : Omega w) (h : LimitAt A x w)
    (incl : ∀ j k s, ListAt A j k s →
      ∃ l b, ListAt B j k l ∧ b ∈ₘ w ∧ Graph s b ∧ Graph l b ∧
        ∀ i E, Get s i E → x ∈ₘ E → ∃ a, Get l i a ∧ y ∈ₘ a) : LimitAt B y w :=
  h.of_group_positions Z hw fun j hj => ⟨j,hj,incl j⟩

#check Above.of_positions
#check LimitAt.of_group_positions
#check LimitAt.of_positions
#print axioms RatLess.numerator_injection
#print axioms Above.of_positions
#print axioms LimitAt.of_group_positions
#print axioms LimitAt.of_positions
end IU.SmallTests

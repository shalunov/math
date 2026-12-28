import IU4101InternalVirtualLimitCompare
import IU4102AddressedCode
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4102.Native
universe u
variable {V : Type u} [Membership V V]

theorem virtual_selected_subset {w A g E j f S T M N : V}
    (map : maps g w A) (onto : ∀ x : V, x ∈ A → ∃ n : V, val g n x)
    {C : V} (prev : graph f (el w) (row C j))
    (link : ∀ k l x y u v : V, val g k x → val g l y → val f k u → val f l v →
      (rel E j u v ↔ x = y))
    (sS : sub S A) (sT : sub T A) (mS : MaskFor w g S M) (mT : MaskFor w g T N) :
    SelectedMatch E j M N f f ↔ sub S T := by
  constructor
  · intro match' x xs
    obtain ⟨k,km,kg⟩ := (mask_exact map onto sS mS x).mp xs
    obtain ⟨u,ku⟩ := total prev (typed map kg).1
    obtain ⟨l,v,ln,lv,h⟩ := match' k u km ku
    obtain ⟨y,ly⟩ := total map (typed prev lv).1
    have e := (link k l x y u v kg ly ku lv).mp h
    exact e.symm ▸ (mask_exact map onto sT mT y).mpr ⟨l,ln,ly⟩
  · intro sub' k u km ku
    obtain ⟨_,x,kx,xs⟩ := (mS k).mp km
    obtain ⟨l,ln,lx⟩ := (mask_exact map onto sT mT x).mp (sub' x xs)
    obtain ⟨v,lv⟩ := total prev (typed map lx).1
    exact ⟨l,v,ln,lv,(link k l x x u v kx lx ku lv).mpr rfl⟩

theorem addressed_successor_ground_subsets (H : ZF V)
    {w a A L C E Q i j g f S T : V} {p q : Option V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (succ' : succ j i)
    (map : maps g w A) (onto : ∀ x : V, x ∈ A → ∃ n : V, val g n x)
    (prev : graph f (el w) (row C j))
    (link : ∀ k l x y u v : V, val g k x → val g l y → val f k u → val f l v →
      (rel E j u v ↔ x = y))
    (sS : sub S A) (sT : sub T A) (cp : ParentIn C j p) (cq : ParentIn C j q) :
    ∃ x y : V, row C i x ∧ row C i y ∧ (rel E i x y ↔ S = T ∧ ParentEq E j p q) := by
  obtain ⟨m,hm⟩ := mask_exists H w g S
  obtain ⟨n,hn⟩ := mask_exists H w g T
  obtain ⟨x,y,hx,hy,h⟩ := codeAddressedSuccessor H hw ha tw lad ia succ'
    (fun k kh => ((hm k).mp kh).1) (fun k kh => ((hn k).mp kh).1)
    prev prev cp cq
  have one := virtual_selected_subset map onto prev link sS sT hm hn
  have two := virtual_selected_subset map onto prev link sT sS hn hm
  refine ⟨x,y,hx,hy,h.trans ?_⟩
  exact ⟨fun ⟨l,r,par⟩ => ⟨ext H (fun u => ⟨one.mp l u,two.mp r u⟩),par⟩,
    fun ⟨e,par⟩ => by subst T; exact ⟨one.mpr (fun _ t => t),two.mpr (fun _ t => t),par⟩⟩

end IU4101InternalCollapse

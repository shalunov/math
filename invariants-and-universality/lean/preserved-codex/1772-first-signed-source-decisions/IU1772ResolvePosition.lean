import IU1772ResolveEnumerate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem enum_block (W : Space M) (ht : t ∈ M) (ot : OrdinalSet t)
    (hn : n ∈ M) (on' : OrdinalSet n) (fm : f ∈ M)
    (go : Governed t (prod t n) f (TakeNext M (prod t n)))
    (hx : x ∈ t) (hk : k ∈ n) (fg : pair g (pair x k) ∈ f) :
    Block M n x g := by
  have onto := enum_order W ht ot hn on' go
  have gt := (pair_mem_prod.mp (go.1.1 fg)).1
  have xm := W.down ht hx
  have km := W.down hn hk
  let A := prod x n ∪ prod {x} k
  have am : A ∈ M := W.union (W.prod xm hn) (W.prod (singleton_mem W xm) km)
  have cut (a) : a ∈ A ↔ a ∈ prod t n ∧ Lex M a (pair x k) := by
    constructor
    · intro ha
      rcases mem_union.mp ha with b|b
      · obtain ⟨y,l,w,m,rfl⟩ := mem_prod.mp b
        exact ⟨pair_mem_prod.mpr ⟨ot.1 _ hx _ l,m⟩,
          (cmp_iff (W.down xm l) (W.down hn m) xm km).mpr (.inl l)⟩
      obtain ⟨y,l,w,m,rfl⟩ := mem_prod.mp b
      rw [mem_singleton.mp l]
      exact ⟨pair_mem_prod.mpr ⟨hx,on'.1 _ hk _ m⟩,
        (cmp_iff xm (W.down km m) xm km).mpr (.inr ⟨rfl,m⟩)⟩
    rintro ⟨a',l⟩
    obtain ⟨y,b,w,c,rfl⟩ := mem_prod.mp a'
    rcases (cmp_iff (W.down ht b) (W.down hn c) xm km).mp l with r|⟨rfl,r⟩
    · exact mem_union.mpr (.inl (pair_mem_prod.mpr ⟨r,c⟩))
    exact mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,r⟩))
  refine ⟨k,hk,A,am,domain_eq.mpr rfl,_,inter_mem W fm (W.prod (W.down ht gt) am),
    ⟨⟨fun _ h => (mem_inter.mp h).2,?_⟩,fun _ _ _ h k =>
      (enum_inj ot go).2 _ _ _ (mem_inter.mp h).1 (mem_inter.mp k).1⟩,?_,?_⟩
  · intro i l
    have it := ot.1 _ gt _ l
    obtain ⟨a,fa,u⟩ := go.1.2 _ it
    have b := (pair_mem_prod.mp (go.1.1 fa)).2
    have k := (onto _ it _ gt _ b _ (pair_mem_prod.mpr ⟨hx,hk⟩) fa fg).mp l
    exact ⟨_,part_pair.mpr ⟨fa,l,(cut _).mpr ⟨b,k⟩⟩,fun _ e => u _ (part_pair.mp e).1⟩
  · intro a ha
    obtain ⟨p,k⟩ := (cut _).mp ha
    obtain ⟨j,l,m⟩ := ordered_index go fg p k
    exact ⟨j,l,part_pair.mpr ⟨m,l,ha⟩⟩
  intro i l j m a ha b hb p q
  exact onto _ (ot.1 _ gt _ l) _ (ot.1 _ gt _ m) _ ((cut _).mp ha).1 _
    ((cut _).mp hb).1 (part_pair.mp p).1 (part_pair.mp q).1

theorem enum_floor (W : Space M) (ht : t ∈ M) (ot : OrdinalSet t)
    (hn : n ∈ M) (go : Governed t (prod t n) f (TakeNext M (prod t n)))
    (hk : k ∈ n) (hx : x ∈ t) (fg : pair g (pair x k) ∈ f) : x ⊆ g := by
  induction x using ZFSet.inductionOn generalizing g with
  | _ x ih =>
    intro y yx
    have yt := ot.1 _ hx _ yx
    have km := W.down hn hk
    obtain ⟨i,ig,m⟩ := ordered_index go fg (pair_mem_prod.mpr ⟨yt,hk⟩)
      ((cmp_iff (W.down ht yt) km (W.down ht hx) km).mpr (.inl yx))
    have sub := ih _ yx yt m
    have gt := (pair_mem_prod.mp (go.1.1 fg)).1
    by_cases eq : y = i
    · exact eq.symm ▸ ig
    exact ot.2.1 _ gt _ ig _ (ord_cut (ot.sub yt) (ot.sub (ot.1 _ gt _ ig)) sub eq)

def Positions (M n t f : ZFSet.{u}) :=
  Injects t (prod t n) f ∧ Increasing M t (prod t n) f ∧
  ∀ x ∈ t, ∀ k ∈ n, ∃ g ∈ t, pair g (pair x k) ∈ f ∧
    ∃ s ∈ t, Step g s ∧ Index M n t x s ∧ x ∈ s

theorem positions (W : Space M) (h : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (ht : Indexed M t) (nt : Next M n t) :
    ∃ f ∈ M, Positions M n t f := by
  have o := nt.2.1.1
  obtain ⟨f,fm,go⟩ := lex_enum W ht nt.2.1 hn.1 reg.1.1 dn (Indexed.product W h ht hn)
  have rt := successor_regular W h hn reg dn hi ht nt
  refine ⟨f,fm,enum_inj o go,enum_order W ht.1 o hn.1 reg.1.1 go,?_⟩
  intro x hx k hk
  obtain ⟨g,gt,fg⟩ := enum_full W h hn reg dn hi ht nt fm go _ hx _ hk
  obtain ⟨s,st,step⟩ := ordinal_step o gt
    (larger W h.index (o.1 _ nt.1 _ dn) hi ht.1 rt gt)
  refine ⟨g,gt,fg,s,st,step,⟨g,gt,step,enum_block W ht.1 o hn.1 reg.1.1 fm go hx hk fg⟩,?_⟩
  by_cases eq : x = g
  · exact eq.symm ▸ step.1
  exact step.2.1 x (ord_cut (o.sub hx) (o.sub gt) (enum_floor W ht.1 o hn.1 go hk hx fg) eq)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

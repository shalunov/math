import UpperRankInternal
import IU13BWLevels
import IU13B1Inaccessible
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H a b : M.obj}

/-- The original regular uncountable ordinal has no last member, proved
with the actual ambient internal singleton function witnessing cofinality
one if a last member were given. -/
theorem inaccessible_no_last (h : Inaccessible M κ) (ha : M.mem a κ) :
    ∃ b, M.mem b κ ∧ M.mem a b := by
  classical
  apply Classical.byContradiction
  intro no
  have top (x : M.obj) (hx : M.mem x κ) : x = a ∨ M.mem x a :=
    (h.1.1.2.2 _ _ hx ha).elim Or.inl fun o =>
      o.elim Or.inr fun q => (no ⟨x,hx,q⟩).elim
  have one (x : M.obj) : M.mem x M.one ↔ x = M.empty := by
    unfold Sets.one
    exact (M.mem_succ _ _).trans ⟨fun o =>
      o.elim (fun q => (M.laws.empty_spec _ q).elim) id, Or.inr⟩
  let f := M.singleton (M.ordered M.empty a)
  have graph (x y : M.obj) : M.atPair f x y ↔ x = M.empty ∧ y = a := by
    change M.mem (M.ordered x y) (M.pair (M.ordered M.empty a) (M.ordered M.empty a)) ↔ _
    rw [M.laws.pair_spec, or_self]
    exact ⟨ordered_inj, fun ⟨rfl,rfl⟩ => rfl⟩
  have read : M.app f M.empty = a :=
    M.laws.application _ _ _ ((graph _ _).mpr ⟨rfl,rfl⟩)
      (fun _ p => ((graph _ _).mp p).2)
  have map : M.Map f M.one κ := by
    constructor
    · intro t ht
      have same : t = M.ordered M.empty a :=
        ((M.laws.pair_spec _ _ _).mp ht).elim id id
      exact ⟨M.empty,(one _).mpr rfl,same.trans (congrArg (M.ordered M.empty) read.symm)⟩
    · intro x hx
      have eq := (one x).mp hx
      subst x
      rw [read]
      exact ⟨ha,(graph _ _).mpr ⟨rfl,rfl⟩⟩
  have oneκ : M.mem M.one κ :=
    h.1.1.1 _ h.2.1 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  exact h.2.2.1.2.2 M.one oneκ
    ⟨f,map,fun x hx => ⟨M.empty,(one _).mpr rfl,read.symm ▸ top x hx⟩⟩

private theorem ordinal_succ_closed (o : M.Ordinal a) : M.Ordinal (M.succ a) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    rcases (M.mem_succ _ _).mp hx with h|rfl
    · exact (M.mem_succ _ _).mpr (.inl (o.1 _ h _ hy))
    · exact (M.mem_succ _ _).mpr (.inl hy)
  · intro x hx
    exact ((M.mem_succ _ _).mp hx).elim (o.2.1 x) (fun eq => eq.symm ▸ o.1)
  · intro x y hx hy
    rcases (M.mem_succ _ _).mp hx with h|rfl <;>
      rcases (M.mem_succ _ _).mp hy with j|rfl
    · exact o.2.2 _ _ h j
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr j)
    · exact Or.inl rfl

theorem inaccessible_succ_mem (h : Inaccessible M κ) (ha : M.mem a κ) :
    M.mem (M.succ a) κ := by
  obtain ⟨b,hb,ab⟩ := inaccessible_no_last h ha
  have sub : M.sub (M.succ a) b := by
    intro x hx
    exact ((M.mem_succ _ _).mp hx).elim (fun q => (ord_mem h.1.1 hb).1 _ ab _ q)
      (fun e => e.symm ▸ ab)
  rcases ord_compare (ordinal_succ_closed (ord_mem h.1.1 ha)) (ord_mem h.1.1 hb) with q|q
  · exact (M.laws.ext _ _ (fun x => ⟨sub x,q x⟩)).symm ▸ hb
  · exact h.1.1.1 _ hb _ q

theorem rank_subset_mem (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) (s : M.sub b a) : M.mem b (M.app H κ) := by
  obtain ⟨i, hi, hb⟩ := (v.2 _ (at_top _ _) _).mp ha
  exact (v.2 _ (at_top _ _) _).mpr ⟨i,hi,fun x hx => hb _ (s _ hx)⟩

theorem rank_omega_mem (h : Inaccessible M κ) (v : levels M κ H) :
    M.mem M.omega (M.app H κ) :=
  (v.2 _ (at_top _ _) _).mpr ⟨M.omega,h.2.1,v.ordinals h.1.1 (below_top h.2.1)⟩

theorem rank_union_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) : M.mem (M.sUnion a) (M.app H κ) := by
  obtain ⟨i,hi,sub⟩ := (v.2 _ (at_top _ _) _).mp ha
  refine (v.2 _ (at_top _ _) _).mpr ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := (M.laws.union_spec _ _).mp hx
  exact v.trans h.1.1 (below_top hi) _ (sub _ hy) _ hxy

theorem rank_power_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) : M.mem (M.power a) (M.app H κ) := by
  obtain ⟨i,hi,sub⟩ := (v.2 _ (at_top _ _) _).mp ha
  have si := inaccessible_succ_mem h hi
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ i,si,?_⟩
  intro x hx
  exact (v.2 _ (below_top si) _).mpr
    ⟨i,at_top _ _,fun w hw => sub _ ((M.laws.power_spec _ _).mp hx _ hw)⟩

theorem rank_pair_mem (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) (hb : M.mem b (M.app H κ)) :
    M.mem (M.pair a b) (M.app H κ) := by
  obtain ⟨i,hi,sa⟩ := (v.2 _ (at_top _ _) _).mp ha
  obtain ⟨j,hj,sb⟩ := (v.2 _ (at_top _ _) _).mp hb
  have common : ∃ n, M.mem n κ ∧ M.sub a (M.app H n) ∧ M.sub b (M.app H n) := by
    rcases h.1.1.2.2 _ _ hi hj with eq|lt|lt
    · exact ⟨i,hi,sa,eq.symm ▸ sb⟩
    · exact ⟨j,hj,fun x hx => v.mono h.1.1 (below_top hj) lt _ (sa _ hx),sb⟩
    · exact ⟨i,hi,sa,fun x hx => v.mono h.1.1 (below_top hi) lt _ (sb _ hx)⟩
  obtain ⟨n,hn,sa,sb⟩ := common
  have sn := inaccessible_succ_mem h hn
  have ma := (v.2 _ (below_top sn) a).mpr ⟨n,at_top _ _,sa⟩
  have mb := (v.2 _ (below_top sn) b).mpr ⟨n,at_top _ _,sb⟩
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ n,sn,?_⟩
  intro x hx
  exact ((M.laws.pair_spec _ _ _).mp hx).elim (fun q => q.symm ▸ ma) (fun q => q.symm ▸ mb)

theorem rank_separation (v : levels M κ H)
    (p : Formula) (s : Nat → UpperDomain M (M.app H κ))
    (a : UpperDomain M (M.app H κ)) :
    ∃ b : UpperDomain M (M.app H κ), ∀ x : UpperDomain M (M.app H κ),
      UpperDomain.rel x b ↔ UpperDomain.rel x a ∧ p.holds UpperDomain.rel (push x s) :=
  UpperDomain.separation (fun _ hd _ sb => rank_subset_mem v hd sb) p s a

end IU13B2.Dyadic.InternalTree.Loom


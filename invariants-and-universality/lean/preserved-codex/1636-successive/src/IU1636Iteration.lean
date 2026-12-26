import IU1636Receivers

/-! A dense presentation of the two-step iteration for §16.3.6.
A negative instruction carries a decision of the actual name F(t).
This file uses the record and roster types of §16.3.3. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633
variable {P : Type} [Preorder P]
abbrev Roster := Labels → Option (Record (Fin 2) lam)
abbrev Table (P : Type) [Preorder P] := Square → Index (PosetRO P) Labels

structure Pair (F : Table P) (e : Roster) where
  base : P
  data : Record (Fin 2) lam
  func : ∀ a b c, (a,b) ∈ data.bits → (a,c) ∈ data.bits → b = c
  past : ∀ n m t, (n,m,t) ∈ data.neg →
    ∃ a, condition base ≤ (F t).piece a ∧ Contains e data n a
  apart : ∀ n m t c, (n,m,t) ∈ data.neg → (n,m,c) ∈ data.pos → Avoid data.bits t c

namespace Pair
variable {F : Table P} {e : Roster}
instance : Preorder (Pair F e) := Preorder.lift fun p => (p.base,p.data)
def empty (F : Table P) (e : Roster) (p : P) : Pair F e :=
  ⟨p,⟨∅,∅,∅⟩, by simp, by simp, by simp⟩
instance [Nonempty P] : Nonempty (Pair F e) := ⟨empty F e (Classical.arbitrary P)⟩

theorem fst {p q : Pair F e} (h : p ≤ q) : p.base ≤ q.base := h.1
theorem more {p q : Pair F e} (h : p ≤ q) : p.data ≤ q.data := h.2
def move (p : Pair F e) {q : P} (h : q ≤ p.base) : Pair F e where
  base := q
  data := p.data
  func := p.func
  past := by
    intro n m t ht
    obtain ⟨a,ha,hw⟩ := p.past n m t ht
    exact ⟨a,(condition_mono h).trans ha,hw⟩
  apart := p.apart

theorem localTable (p : Pair F e) :
    ∃ f : Square → Labels, ∃ r : Cond f e, r.data = p.data := by
  classical
  have sel (t : Square) : ∃ a : Labels, ∀ n m, (n,m,t) ∈ p.data.neg →
      Contains e p.data n a := by
    by_cases h : ∃ n m, (n,m,t) ∈ p.data.neg
    · obtain ⟨n,m,h⟩ := h
      obtain ⟨a,ha,_⟩ := p.past n m t h
      refine ⟨a,fun i j hij => ?_⟩
      obtain ⟨b,hb,hw⟩ := p.past i j t hij
      have eq : a = b := by
        by_contra hn
        exact positive _ (bot_unique ((le_inf ha hb).trans
          (disjoint_iff_inf_le.mp ((F t).apart hn))))
      exact eq.symm ▸ hw
    · exact ⟨t 0,fun n m hn => (h ⟨n,m,hn⟩).elim⟩
  choose f hf using sel
  exact ⟨f,⟨p.data,p.func,fun n m t ht => hf t n m ht,p.apart⟩,rfl⟩

theorem transfer (p : Pair F e) {f : Square → Labels} (r : Cond f e)
    (hr : r.data ≤ p.data) (hn : r.data.neg = p.data.neg) :
    ∃ q ≤ p, q.data = r.data := by
  refine ⟨⟨p.base,r.data,r.func,?_,r.apart⟩,⟨le_rfl,hr⟩,rfl⟩
  intro n m t ht
  obtain ⟨a,ha,hw⟩ := p.past n m t (hn ▸ ht)
  exact ⟨a,ha,hw.mono hr⟩

theorem splitBits (p : Pair F e) (a b : Labels) (hne : a ≠ b) :
    ∃ q ≤ p, ∃ j, ((a,j),true) ∈ q.data.bits ∧ ((b,j),false) ∈ q.data.bits := by
  obtain ⟨f,r,hr⟩ := p.localTable
  obtain ⟨s,hs,hn,j,h₁,h₂⟩ := r.splitBits a b hne
  obtain ⟨q,hq,h⟩ := p.transfer s ((Cond.more hs).trans_eq hr) (hn.trans (congrArg _ hr))
  exact ⟨q,hq,j,by rw [h]; exact ⟨h₁,h₂⟩⟩

theorem separate (p : Pair F e) (t : Square) (s : Finset Square) (ht : t ∉ s) :
    ∃ q ≤ p, q.data.neg = p.data.neg ∧ ∃ c : Cylinder (Fin 2),
      Cond.Meets q.data.bits t c ∧ ∀ u ∈ s, Avoid q.data.bits u c := by
  obtain ⟨f,r,hr⟩ := p.localTable
  obtain ⟨v,hv,hn,c,h₁,h₂⟩ := r.separate t s ht
  have h' := hn.trans (congrArg Record.neg hr)
  obtain ⟨q,hq,h⟩ := p.transfer v ((Cond.more hv).trans_eq hr) h'
  exact ⟨q,hq,by rw [h]; exact ⟨h',c,h₁,h₂⟩⟩

-- Variants of IU1633.Cond.cover and exclude for the dependent order.
open Cond (Meets)
theorem cover (p : Pair F e) (n m : ℕ) (t : Square) (h : (n,m,t) ∉ p.data.neg) :
    ∃ q ≤ p, ∃ c, (n,m,c) ∈ q.data.pos ∧ Meets q.data.bits t c := by
  classical
  let s := (p.data.neg.filter fun z => z.1 = n ∧ z.2.1 = m).image fun z => z.2.2
  have ht : t ∉ s := by
    intro ht
    obtain ⟨⟨r,k,u⟩,ha,hb⟩ := Finset.mem_image.mp ht
    obtain ⟨hu,hr,hk⟩ := Finset.mem_filter.mp ha
    change r = n at hr
    change k = m at hk
    change u = t at hb
    subst r k u
    exact h hu
  obtain ⟨q,hq,hn,c,hc,ha⟩ := p.separate t s ht
  let d : Record (Fin 2) lam := ⟨q.data.bits, insert (n,m,c) q.data.pos, q.data.neg⟩
  have hd : d ≤ q.data := ⟨Finset.Subset.refl _, Finset.subset_insert _ _, Finset.Subset.refl _⟩
  refine ⟨⟨q.base,d,q.func,?_,?_⟩,
    ⟨fst hq,hd.trans (more hq)⟩,c,Finset.mem_insert_self _ _,hc⟩
  · intro l k u hu
    obtain ⟨a,hb,hw⟩ := q.past l k u hu
    exact ⟨a,hb,hw.mono hd⟩
  intro r k u w hu hw
  rcases Finset.mem_insert.mp hw with heq|ho
  · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ w = c := by
      simpa only [Prod.mk.injEq] using heq
    exact ha u (Finset.mem_image.mpr ⟨(r,k,u),Finset.mem_filter.mpr
      ⟨hn ▸ (show _ ∈ q.data.neg from hu),rfl,rfl⟩,rfl⟩)
  · exact q.apart r k u w hu ho

theorem exclude (p : Pair F e) (n : ℕ) (t : Square)
    {a : Labels} (ha : condition p.base ≤ (F t).piece a)
    (h : Contains e p.data n a) : ∃ q ≤ p, ∃ m, (n,m,t) ∈ q.data.neg := by
  classical
  obtain ⟨m,hm⟩ := (p.data.pos.image fun z => z.2.1).exists_notMem
  let d : Record (Fin 2) lam := ⟨p.data.bits, p.data.pos, insert (n,m,t) p.data.neg⟩
  have hd : d ≤ p.data := ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_insert _ _⟩
  refine ⟨⟨p.base,d,p.func,?_,?_⟩,⟨le_rfl,hd⟩,m,Finset.mem_insert_self _ _⟩
  · intro r k u hu
    rcases Finset.mem_insert.mp hu with heq|ho
    · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ u = t := by
        simpa only [Prod.mk.injEq] using heq
      exact ⟨a,ha,h.mono hd⟩
    · obtain ⟨b,hb,hw⟩ := p.past r k u ho
      exact ⟨b,hb,hw.mono hd⟩
  · intro r k u c hu hc
    rcases Finset.mem_insert.mp hu with heq|ho
    · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ u = t := by
        simpa only [Prod.mk.injEq] using heq
      exact (hm (Finset.mem_image_of_mem (fun z => z.2.1) hc)).elim
    · exact p.apart r k u c ho hc

end Pair
end IU.Model1636.Steps

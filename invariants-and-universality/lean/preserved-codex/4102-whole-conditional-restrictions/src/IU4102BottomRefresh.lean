import IU4102GluedBottom
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a X Y B z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f g : V}

theorem RawAddressData.refreshBottom (H : ZF V) (zz : void z₀) (za : z₀ ∈ a)
    (rx : RawAddressData w a X) (gf : maps f w w)
    (gb : graph B (el w) (fun v => graph v (el w) Bits)) :
    ∃ X', RawAddressData w a X' ∧ OffSplit z₀ X X' ∧ BottomLine z₀ f X' B := by
  obtain ⟨S,gs,read⟩ := payloadCompose H gf gb
  obtain ⟨X',set'⟩ := changeAtExists H rx.family z₀ S
  have ch := (set' X').mpr rfl
  have fit : EntryFits w z₀ S := ⟨fun _ => gs,fun ⟨r,rz⟩ =>
    (zz _ (succMem rz)).elim,fun l => (l.1 zz).elim⟩
  have raw := changeAtTyped rx fit ch
  have row' := (ch.2 z₀ S).mpr ⟨za,.inl ⟨rfl,rfl⟩⟩
  refine ⟨X',raw,fun _ ne => ch.elsewhere rx ne,?_⟩
  intro m l x ml
  rw [raw.readCell row',read]
  refine ⟨fun lx => ⟨l,ml,lx⟩,?_⟩
  rintro ⟨b,mb,bx⟩
  exact unique gf mb ml ▸ bx

/-- Replace both bottom rows by one board. Below a positive split the
rows coincide, and at a zero split the shared slots still coincide. -/
theorem BottomLayout.refresh (H : ZF V) (ha : ord a) (ka : k ∈ a) (zz : void z₀)
    (za : z₀ ∈ a) (ki : succ k i) (ij : succ i j)
    (lay : BottomLayout w k c₀ c₁ f g) (rx : RawAddressData w a X) (ry : RawAddressData w a Y)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ X Y)
    (gb : graph B (el w) (fun v => graph v (el w) Bits)) :
    ∃ X' Y', RawAddressData w a X' ∧ RawAddressData w a Y' ∧
      OffSplit z₀ X X' ∧ OffSplit z₀ Y Y' ∧
      TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ X' Y' ∧
      BottomLine z₀ f X' B ∧ BottomLine z₀ g Y' B := by
  obtain ⟨X',rx',ox,lx⟩ := rx.refreshBottom H zz za lay.left gb
  obtain ⟨Y',ry',oy,ly⟩ := ry.refreshBottom H zz za lay.right gb
  have same (m n : V) (sh : (void k ∧ SharedIndex c₀ c₁ m n) ∨ (¬ void k ∧ m = n))
      (back : n ∈ w → m ∈ w) (x : V) : rel X' z₀ m x ↔ rel Y' z₀ n x := by
    by_cases mw : m ∈ w
    · obtain ⟨l,ml⟩ := total lay.left mw
      exact (lx _ _ _ ml).symm.trans (ly _ _ _ (lay.common _ _ _ ml sh))
    exact iff_of_false (fun ⟨_,hf,mx⟩ => mw (typed (rx'.roster hf) mx).1)
      (fun ⟨_,hf,nx⟩ => mw (back (typed (ry'.roster hf) nx).1))
  have iz : i ≠ z₀ := fun e => zz k (e ▸ succMem ki)
  have jz : j ≠ z₀ := fun e => zz i (e ▸ succMem ij)
  have xi := SameSplit.links (ox i iz)
  have yi := SameSplit.links (oy i iz)
  have xj := SameSplit.links (ox j jz)
  have yj := SameSplit.links (oy j jz)
  obtain ⟨pre,share,left,right,cross,top,top'⟩ := pair'
  refine ⟨X',Y',rx',ry',ox,oy,⟨?_,?_,?_,?_,?_,?_,?_⟩,lx,ly⟩
  · intro r rk h
    by_cases eq : r = z₀
    · subst r
      have nk : ¬ void k := fun z => z _ rk
      obtain ⟨s,hs⟩ := total rx'.family (ha.1 _ ka _ rk)
      obtain ⟨t,ht⟩ := total ry'.family za
      have st := graphValUnique H (rx'.roster hs) (ry'.roster ht) fun m x =>
        (rx'.readCell hs).symm.trans
          ((same m m (.inr ⟨nk,rfl⟩) (fun h => h) x).trans (ry'.readCell ht))
      subst t
      exact ⟨fun h' => unique rx'.family hs h' ▸ ht,fun h' => unique ry'.family ht h' ▸ hs⟩
    exact (ox r eq h).symm.trans ((pre r rk h).trans (oy r eq h))
  · intro m n sh x
    by_cases eq : k = z₀
    · subst k
      apply same m n (.inl ⟨zz,sh⟩) _ x
      intro nw
      obtain ⟨v,nv⟩ := ry.cellAt za nw
      obtain ⟨_,hf,mv⟩ := (share m n sh v).mpr nv
      exact (typed (rx.roster hf) mv).1
    exact (relReplace (ox k eq) m x).symm.trans
      ((share m n sh x).trans (relReplace (oy k eq) n x))
  · exact fun m n r h l => (xi m r).symm.trans ((left _ _ _ h l).trans (xi n r))
  · exact fun m n r h l => (yi m r).symm.trans ((right _ _ _ h l).trans (yi n r))
  · exact fun m n r b h l => (xi m r).symm.trans ((cross _ _ _ _ h l).trans (yi n b))
  · exact fun m n r h l => (xj m r).symm.trans ((top _ _ _ h l).trans (xj n r))
  exact fun m n r h l => (yj m r).symm.trans ((top' _ _ _ h l).trans (yj n r))

#print axioms RawAddressData.refreshBottom
#print axioms BottomLayout.refresh
end IU4102.Native

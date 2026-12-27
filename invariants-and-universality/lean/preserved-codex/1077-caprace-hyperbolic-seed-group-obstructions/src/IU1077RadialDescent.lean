import IU1077RadialShortcut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {o x y z p q : Pt}

/-- A shortest path starting with an ascent followed by a descent could
be shortened at their common high vertex. A horizontal step followed by
a descent can instead be taken via the parent of the horizontal edge. -/
theorem no_drop_next (h : ¬ Drops o x y) (a : Nbr x z) (b : gap z y + 1 = gap x y) :
    gap o x ≤ gap o z ∧ ¬ Drops o z y := by
  have ht := a.near o
  have l : gap o x ≤ gap o z := by
    by_contra hn
    exact h ⟨_,⟨a,by omega⟩,b⟩
  refine ⟨l,?_⟩
  rintro ⟨p,hp,k⟩
  by_cases e : gap o x = gap o z
  · obtain ⟨q,u,v⟩ := roof a e
    have := v.clique hp
    have := tri q p y
    exact h (first_lower u (by omega))
  have hx : Parent o z x := ⟨a.symm,by omega⟩
  have := hx.clique hp
  have := tri x p y
  omega

theorem no_drop_le (h : ¬ Drops o x y) : gap o x ≤ gap o y := by
  induction n : gap x y generalizing x with
  | zero => rw [eq_zero n]
  | succ k ih =>
    obtain ⟨z,a,b⟩ := peel (by omega : 0 < gap x y)
    have l := no_drop_next h a b
    exact l.1.trans (ih l.2 (by omega))

theorem no_drop_both (h : ¬ Drops o x y) (k : ¬ Drops o y x)
    (pos : 0 < gap x y) :
    ∃ z, Nbr x z ∧ gap z y + 1 = gap x y ∧ gap o x = gap o z ∧
      ¬ Drops o z y ∧ ¬ Drops o y z := by
  obtain ⟨z,a,b⟩ := peel pos
  obtain ⟨l,m⟩ := no_drop_next h a b
  have hz := no_drop_le m
  have hx := no_drop_le k
  refine ⟨z,a,b,by omega,m,?_⟩
  rintro ⟨p,hp,e⟩
  have t := tri p z x
  rw [sym y z] at e
  have := a.symm.bound
  apply k (first_lower hp _)
  rw [sym y x]
  omega

theorem descent (g : 4 ≤ gap x y) : Drops o x y ∨ Drops o y x := by
  by_contra! hn
  obtain ⟨b,ab',e₁,u,hb,hb'⟩ := no_drop_both hn.1 hn.2 (by omega)
  obtain ⟨c,bc',e₂,v,hc,hc'⟩ := no_drop_both hb hb' (by omega)
  obtain ⟨d,cd',e₃,w,hd,hd'⟩ := no_drop_both hc hc' (by omega)
  obtain ⟨e,de',e₄,s,_⟩ := no_drop_both hd hd' (by omega)
  have h : gap x e = 4 := by
    have := tri x e y
    have := tri x b e
    have := tri b c e
    have := tri c d e
    have := ab'.bound
    have := bc'.bound
    have := cd'.bound
    have := de'.bound
    omega
  obtain ⟨p,hp,hq⟩ := four_shortcut ab' bc' cd' de' u v w s h
  have := tri p e y
  exact hn.1 (first_lower hp (by omega))

theorem lower_pair (h : gap o x = gap o y) (hg : 4 ≤ gap x y) :
    ∃ p q, Parent o x p ∧ Parent o y q ∧ gap p q + 2 = gap x y := by
  have aux {a b} (k : Drops o a b) (e : gap o a = gap o b) :
      ∃ p q, Parent o a p ∧ Parent o b q ∧ gap p q + 2 = gap a b := by
    obtain ⟨p,hp,t⟩ := k
    have hb : Drops o b p := by
      by_contra hn
      have := no_drop_le hn
      have := hp.2
      omega
    obtain ⟨q,hq,g⟩ := hb
    rw [sym q p,sym b p] at g
    exact ⟨_,_,hp,hq,by omega⟩
  rcases descent (o := o) hg with r|r
  · exact aux r h
  obtain ⟨q,p,hq,hp,e⟩ := aux r h.symm
  rw [sym q p,sym y x] at e
  exact ⟨_,_,hp,hq,e⟩

theorem parent_bound (h : gap o x = gap o y) (k : gap x y ≤ 5)
    (a : Parent o x p) (b : Parent o y q) : gap p q ≤ 5 := by
  by_cases l : 4 ≤ gap x y
  · obtain ⟨u,v,hu,hv,e⟩ := lower_pair h l
    have := a.clique hu
    have := hv.clique b
    have := tri p u v
    have := tri p v q
    omega
  have := a.1.symm.bound
  have := b.1.bound
  have := tri p x y
  have := tri p y q
  omega

end
end IU1077.Cap.Development.Radial

import CohenRoster16410

/-! Internal finite subsets and compatibility in the actual forcing. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B a b n p q : M.obj}

theorem finite_of_le (h : M.AtMost A n) (hn : M.mem n M.omega) : FiniteSet M A := by
  obtain ⟨c,_,hc,e⟩ := below_cardinal M.omega_card
    (A := A) (fun u => smaller M.omega_card hn (trans u h))
  obtain ⟨z,hz,u⟩ := M.laws.choice A
  obtain ⟨d,cd,v,_⟩ := initial hz
  have le := trans (small_of_equinum u) (small_of_equinum v)
  have back := trans (sym_bound v) (sym_bound u)
  rcases ord_compare cd.1 M.omega_ord with s|s
  · exact (smaller M.omega_card hc (trans (sub_bound s) (trans back e))).elim
  · exact ⟨d,s,antisymm le back⟩

theorem finite_sub (sub : M.sub A B) (hb : FiniteSet M B) : FiniteSet M A := by
  obtain ⟨n,hn,e⟩ := hb
  exact finite_of_le (trans (sub_bound sub) (small_of_equinum e)) hn

theorem delete_bound (h : M.AtMost A (M.succ n)) (hx : M.mem a A)
    (s : M.sub B A) (hn : ¬M.mem a B) : M.AtMost B n := by
  obtain ⟨f,hf,j⟩ := h
  obtain ⟨r,hr⟩ := M.relate B n (push f (push n (M.env a)))
    (fun u => M.atPair (u 2) (u 0) (u 1) ∨
      (M.atPair (u 2) (u 0) (u 3) ∧ M.atPair (u 2) (u 4) (u 1))) (by sets16410)
  change M.Rel B n r (fun x y => M.atPair f x y ∨ (M.atPair f x n ∧ M.atPair f a y)) at hr
  have diff (x) (u : M.mem x B) (e : M.atPair f x (M.app f a)) : False :=
    hn ((j _ _ (s _ u) hx (map_at hf e)) ▸ u)
  apply disjoint_codes hr
  · intro x ux
    obtain ⟨v,t⟩ := hf.2 _ (s x ux)
    rcases (M.mem_succ _ _).mp v with e|e
    · exact ⟨_,e,.inl t⟩
    · obtain ⟨w,p⟩ := hf.2 _ hx
      rcases (M.mem_succ _ _).mp w with d|d
      · exact ⟨_,d,.inr ⟨e ▸ t,p⟩⟩
      · exact (diff _ ux ((e.trans d.symm) ▸ t)).elim
  · intro x y z u v _ t w
    rcases t with e|⟨e,b⟩ <;> rcases w with d|⟨d,c⟩
    · exact j _ _ (s _ u) (s _ v) ((map_at hf e).trans (map_at hf d).symm)
    · exact (diff _ u ((map_at hf c).symm ▸ e)).elim
    · exact (diff _ v ((map_at hf b).symm ▸ d)).elim
    · exact j _ _ (s _ u) (s _ v) ((map_at hf e).trans (map_at hf d).symm)

theorem finite_union (u : FiniteSet M A) (v : FiniteSet M B) :
    FiniteSet M (M.sUnion (M.pair A B)) := by
  obtain ⟨n,hn,f,hf,i,o⟩ := v
  let C := M.sUnion (M.pair A B)
  have parts (x) : M.mem x C ↔ M.mem x A ∨ M.mem x B := by
    unfold C
    rw [M.laws.union_spec]
    constructor
    · rintro ⟨a,p,t⟩
      rcases (M.laws.pair_spec _ _ _).mp p with e|e <;> subst a
      · exact .inl t
      · exact .inr t
    · rintro (h|h)
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  let cover (m : M.obj) := ∃ D, FiniteSet M D ∧ M.sub A D ∧
    ∀ x j, M.atPair f x j → M.mem j m → M.mem x D
  have all (m) (hm : M.mem m M.omega) : cover m := by
    refine M.induct (push M.omega (push A (M.env f)))
      (fun s => ∃ D, (∃ k, M.mem k (s 1) ∧ M.Equinum D k) ∧ M.sub (s 2) D ∧
        ∀ x j, M.atPair (s 3) x j → M.mem j (s 0) → M.mem x D)
      (by sets16410) ?_ ?_ m hm
    · exact ⟨A,u,fun _ h => h,fun _ _ _ h => (M.laws.empty_spec _ h).elim⟩
    · intro l _ ih
      change cover l at ih
      change cover (M.succ l)
      obtain ⟨D,fin,s,g⟩ := ih
      by_cases h : ∃ x, M.atPair f x l ∧ ¬M.mem x D
      · obtain ⟨x,p,ne⟩ := h
        refine ⟨_,finite_adjoin fin ne,fun _ t => (M.adjoin_iff _ _ _).mpr (.inl (s _ t)),?_⟩
        intro y j q r
        apply (M.adjoin_iff _ _ _).mpr
        rcases (M.mem_succ _ _).mp r with t|rfl
        · exact .inl (g _ _ q t)
        · exact .inr (i _ _ (pair_domain hf q).1 (pair_domain hf p).1
            ((map_at hf q).trans (map_at hf p).symm))
      · refine ⟨D,fin,s,?_⟩
        intro y j q r
        rcases (M.mem_succ _ _).mp r with t|rfl
        · exact g _ _ q t
        · exact Classical.byContradiction fun t => h ⟨_,q,t⟩
  obtain ⟨D,fin,s,h⟩ := all n hn
  apply finite_sub (B := D) _ fin
  intro x hx
  exact ((parts _).mp hx).elim (s x) fun y => h _ _ (hf.2 _ y).2 (hf.2 _ y).1

theorem compatible (a : M.AddCondition p) (b : M.AddCondition q)
    (agree : ∀ i n x y, M.bit p i n x → M.bit q i n y → x = y) :
    ∃ r, M.AddCondition r ∧ M.sub p r ∧ M.sub q r := by
  let r := M.sUnion (M.pair p q)
  have l : M.sub p r := fun _ h =>
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
  have u : M.sub q r := fun _ h =>
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  have either (x) (h : M.mem x r) : M.mem x p ∨ M.mem x q := by
    obtain ⟨v,e,t⟩ := (M.laws.union_spec _ _).mp h
    rcases (M.laws.pair_spec _ _ _).mp e with s|s <;> subst v
    · exact .inl t
    · exact .inr t
  refine ⟨r,⟨finite_union a.1 b.1,fun t ht => (either _ ht).elim (a.2.1 t) (b.2.1 t),?_⟩,l,u⟩
  intro i n x y s t
  rcases either _ s with h|h <;> rcases either _ t with k|k
  · exact a.2.2 _ _ _ _ h k
  · exact agree _ _ _ _ h k
  · exact (agree _ _ _ _ k h).symm
  · exact b.2.2 _ _ _ _ h k

end IU16410.ZFCModel

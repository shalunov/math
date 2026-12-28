import CrossUniformReceiver
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

theorem diagonal (V : ZFCModel.{0}) (a : V.obj) : ¬V.AtMost (V.power a) a := by
  rintro ⟨f,m,inj⟩
  obtain ⟨d,h⟩ := V.cut a (V.env f)
    (fun s => ∃ x, V.atPair (s 1) x (s 0) ∧ ¬V.mem (s 0) x) (by int16410)
  have hd := (V.laws.power_spec _ _).mpr (show V.sub d a from fun _ e => ((h _).mp e).1)
  obtain ⟨k,l⟩ := m.2 _ hd
  have no : ¬ V.mem (V.app f d) d := by
    intro t
    obtain ⟨x,u,b⟩ := ((h _).mp t).2
    have e := inj _ _ (pair_domain m u).1 hd (map_at m u)
    subst x
    exact b t
  exact no ((h _).mpr ⟨k,d,l,no⟩)

structure Boundary (V : ZFCModel.{0}) (k χ : V.obj) : Prop where
  next : V.Next k χ
  above : ¬V.AtMost χ k
  below : ∀ x, V.mem x χ → V.AtMost x k

theorem boundary (hk : V.InfiniteCard k) : ∃ χ, Boundary V k χ := by
  obtain ⟨a,oa,e⟩ := V.laws.choice (V.power k)
  have n : ¬V.AtMost a k := fun b => diagonal V k
    (ZFCModel.trans (small_of_equinum e) b)
  obtain ⟨B,h⟩ := V.cut (V.succ a) (V.env k)
    (fun s => ¬ V.AtMost (s 0) (s 1)) (by sets16410)
  change ∀ x, V.mem x B ↔ V.mem x (V.succ a) ∧ ¬V.AtMost x k at h
  have ha := (h _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),n⟩
  obtain ⟨χ,hχ,min⟩ := V.laws.foundation _ (nonempty_set ha)
  obtain ⟨m,no⟩ := (h _).mp hχ
  have o : V.Ordinal χ := ((V.mem_succ _ _).mp m).elim (ord_mem oa) (fun l => l.symm ▸ oa)
  have sub : V.sub χ a := ((V.mem_succ _ _).mp m).elim (oa.1 _) (fun l _ t => l ▸ t)
  have below : ∀ x, V.mem x χ → V.AtMost x k :=
    fun x hx => Classical.byContradiction fun neg => min x hx ((h _).mpr
      ⟨(V.mem_succ _ _).mpr (.inl (sub _ hx)),neg⟩)
  have card : V.Card χ := ⟨o,fun b hb t => no (ZFCModel.trans (sym_bound t) (below _ hb))⟩
  have big := (ord_compare hk.1.1 o).resolve_left fun u => no (sub_bound u)
  refine ⟨χ,⟨card,big,?_⟩,no,below⟩
  intro c hc u
  rcases ord_compare o hc.1 with s|s
  · rcases ord_compare hc.1 o with l|l
    · exact .inl (V.laws.ext _ _ fun x => ⟨l x,s x⟩)
    exact (smaller hc u (below _ l)).elim
  exact .inr s

theorem regular (hk : V.InfiniteCard k) (w : Boundary V k χ) : V.Cofinality χ χ := by
  have o := w.next.1.1
  have inf : V.InfiniteCard χ := ⟨w.next.1,.inr (hk.2.elim
    (fun e => e ▸ w.next.2.1) (fun h => o.1 _ w.next.2.1 _ h))⟩
  refine ⟨w.next.1,?_,?_⟩
  · obtain ⟨r,s⟩ := V.relate χ χ (V.env χ) (fun t => t 0 = t 1) (by int16410)
    obtain ⟨f,m,e⟩ := select s (fun x h => ⟨x,h,rfl⟩)
    exact ⟨_,m,fun x hx => ⟨_,hx,.inl (e _ hx)⟩⟩
  · rintro b hb ⟨f,m,c⟩
    obtain ⟨r,h⟩ := V.relate b χ (V.env f)
      (fun t => ∃ y, V.atPair (t 2) (t 0) y ∧ V.mem (t 1) y) (by int16410)
    apply w.above
    refine cover_bound (r := r) hk (w.below _ hb) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,l⟩ := larger inf hx
      obtain ⟨i,hi,q⟩ := c y hy
      have v : V.mem x (V.app f i) :=
        q.elim (fun t => t ▸ l) (fun t => o.2.1 _ (m.2 _ hi).1 _ t _ l)
      exact ⟨i,hi,(h.2 _ _ hi hx).mpr ⟨_,(m.2 _ hi).2,v⟩⟩
    intro i hi U defn
    refine ZFCModel.trans (sub_bound ?_) (w.below _ (m.2 _ hi).1)
    intro x hx
    obtain ⟨a,t,j⟩ := (h.2 _ _ hi ((defn _).mp hx).1).mp ((defn _).mp hx).2
    rw [show V.app f i = a from map_at m t]
    exact j

end IU13B2.Dyadic.Fragment

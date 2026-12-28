import IU13BNativeMSRawRank

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem internal_finite_order_wf {Q R n : M.obj} (nw : M.mem n M.omega)
    (size : M.AtMost Q n)
    (irr : ∀ a, M.mem a Q → ¬M.atPair R a a)
    (tra : ∀ a b c, M.atPair R a b → M.atPair R b c → M.atPair R a c) :
    InternallyWellFounded M Q R := by
  classical
  by_contra bad
  obtain ⟨B,H,BQ,hm,d⟩ := internal_descending_sequence bad
  have hQ : M.Map H M.omega Q := ⟨hm.1,fun i iw => ⟨BQ _ (hm.2 _ iw).1,(hm.2 _ iw).2⟩⟩
  have all := internal_order_descent_all hQ tra d
  have inj : M.InjOn H M.omega := by
    intro i j iw jw eq
    rcases M.omega_ord.2.2 _ _ iw jw with e|e|e
    · exact e
    · exact (irr _ (hQ.2 _ jw).1 (eq ▸ all _ jw _ e)).elim
    · exact (irr _ (hQ.2 _ iw).1 (eq.symm ▸ all _ iw _ e)).elim
  exact smaller M.omega_card nw (IU16410.ZFCModel.trans ⟨H,hQ,inj⟩ size)

theorem internal_finite_order_sort {Q R n : M.obj} (nw : M.mem n M.omega)
    (size : M.AtMost Q n)
    (irr : ∀ a, M.mem a Q → ¬M.atPair R a a)
    (tra : ∀ a b c, M.atPair R a b → M.atPair R b c → M.atPair R a c)
    (trich : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a)
    (dom : ∀ a b, M.atPair R a b → M.mem a Q ∧ M.mem b Q) :
    ∃ i f, M.mem i M.omega ∧ M.Map f Q i ∧ M.InjOn f Q ∧ M.Onto f Q i ∧
      ∀ a b, M.mem a Q → M.mem b Q →
        (M.mem (M.app f a) (M.app f b) ↔ M.atPair R a b) := by
  have wf := internal_finite_order_wf nw size irr tra
  have sep : ∀ a b, M.mem a Q → M.mem b Q → a ≠ b →
      ∃ z, M.mem z Q ∧
        ((M.atPair R z a ∧ ¬M.atPair R z b) ∨ (M.atPair R z b ∧ ¬M.atPair R z a)) := by
    intro a b ha hb ne
    rcases trich _ _ ha hb with e|e|e
    · exact (ne e).elim
    · exact ⟨a,ha,.inr ⟨e,irr _ ha⟩⟩
    · exact ⟨b,hb,.inl ⟨e,irr _ hb⟩⟩
  obtain ⟨T,f,fm,fo,fi,tt,edge⟩ := actual_internal_mostowski wf sep
  have o : M.Ordinal T := by
    refine ⟨tt,?_,?_⟩
    · intro x hx y yx z zy
      obtain ⟨a,aq,rfl⟩ := fo _ hx
      obtain ⟨b,bq,rfl⟩ := fo _ (tt _ hx _ yx)
      obtain ⟨c,cq,rfl⟩ := fo _ (tt _ (tt _ hx _ yx) _ zy)
      exact (edge _ _ cq aq).mpr
        (tra _ _ _ ((edge _ _ cq bq).mp zy) ((edge _ _ bq aq).mp yx))
    · intro x y hx hy
      obtain ⟨a,aq,rfl⟩ := fo _ hx
      obtain ⟨b,bq,rfl⟩ := fo _ hy
      exact (trich _ _ aq bq).elim (fun e => .inl (congrArg (M.app f) e)) (fun e =>
        e.elim (fun e => .inr (.inl ((edge _ _ aq bq).mpr e)))
          (fun e => .inr (.inr ((edge _ _ bq aq).mpr e))))
  have Tw : M.mem T M.omega := by
    rcases ord_compare o M.omega_ord with sub | h
    · obtain ⟨g,gm,gi,_,_⟩ := inverse fm fi fo
      exact (smaller M.omega_card nw (IU16410.ZFCModel.trans (sub_bound sub)
        (IU16410.ZFCModel.trans ⟨g,gm,gi⟩ size))).elim
    · exact h
  have _ := dom
  exact ⟨T,f,Tw,fm,fi,fo,edge⟩

end IU13B1.Large

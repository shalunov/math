import IU13BWRealize

/-! Choose a limit height internally, even for an externally ill-founded model.
The diagonal subset excludes an injection of the power set into its base. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}} {δ θ : M.obj}

theorem larger_infinite (o : M.Ordinal θ) :
    ∃ t, M.InfiniteCard t ∧ M.mem θ t := by
  have big : ∃ X, M.Ordinal X ∧ M.sub θ X ∧ M.sub M.omega X := by
    rcases ord_cases o M.omega_ord with h|h|h
    · subst θ
      exact ⟨_,M.omega_ord,fun _ p => p,fun _ p => p⟩
    · exact ⟨_,M.omega_ord,M.omega_ord.1 _ h,fun _ p => p⟩
    · exact ⟨_,o,fun _ p => p,o.1 _ h⟩
  obtain ⟨X,_,st,sw⟩ := big
  obtain ⟨α,oa,f,hf,inj,_⟩ := M.laws.choice (M.power X)
  obtain ⟨t,card,⟨e,he,i,_⟩,_⟩ := initial oa
  have pt : M.AtMost (M.power X) t :=
    ZFCModel.trans (show M.AtMost (M.power X) α from ⟨f,hf,inj⟩) ⟨e,he,i⟩
  have diag : ¬M.sub t X := by
    intro sub
    obtain ⟨g,hg,ig⟩ := ZFCModel.trans pt (sub_bound sub)
    obtain ⟨D,hD⟩ := M.cut X (M.env g)
      (fun s => ¬∃ Y, M.atPair (s 1) Y (s 0) ∧ M.mem (s 0) Y) (by int16410)
    change ∀ x, M.mem x D ↔ M.mem x X ∧ ¬ ∃ Y, M.atPair g Y x ∧ M.mem x Y at hD
    have m : M.mem D (M.power X) := (M.laws.power_spec _ _).mpr fun _ p => ((hD _).mp p).1
    obtain ⟨u,v⟩ := hg.2 _ m
    have n : ¬M.mem (M.app g D) D := fun p => ((hD _).mp p).2 ⟨D,v,p⟩
    apply n
    refine (hD _).mpr ⟨u,?_⟩
    rintro ⟨Y,b,c⟩
    have eq := ig _ _ (pair_domain hg b).1 m (map_at hg b)
    exact n (eq ▸ c)
  have taller (y) (oy : M.Ordinal y) (s : M.sub y X) : M.mem y t := by
    rcases ord_cases oy card.1 with rfl|h|h
    · exact (diag s).elim
    · exact h
    · exact (diag (fun _ m => s _ (oy.1 _ h _ m))).elim
  exact ⟨t,⟨card,.inr (taller _ M.omega_ord sw)⟩,taller _ o st⟩

theorem limit_height (o : M.Ordinal θ) (d : M.mem δ θ) (L : M.obj) :
    ∃ t, M.Ordinal t ∧ M.mem θ t ∧ room M δ t ∧
      (∀ i, M.mem i t → M.mem (M.succ i) t) ∧
      ∀ H, levels M t H → M.mem L (M.app H t) := by
  obtain ⟨z,oz,m,⟨c,b,a,k,p,q,u⟩,high⟩ := sufficient_height o d L
  obtain ⟨t,inf,zt⟩ := larger_infinite oz
  have ord := inf.1.1
  refine ⟨t,ord,ord.1 _ zt _ m,⟨c,b,a,ord.1 _ zt _ k,p,q,u⟩,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,ij⟩ := larger inf hi
    have inside : M.sub (M.succ i) j := by
      intro y hy
      rcases (M.mem_succ _ _).mp hy with h|rfl
      · exact ord.2.1 _ hj _ ij _ h
      · exact ij
    rcases ord_cases (next_ordinal (ord_mem ord hi)) ord with e|e|e
    · rw [e] at inside
      exact (not_self M j (inside _ hj)).elim
    · exact e
    · exact (not_self M j (inside _ ((next_ordinal (ord_mem ord hi)).1 _ e _ hj))).elim
  · intro H h
    obtain ⟨V,v⟩ := h.restrict ord zt
    apply h.mono ord (at_top _ _) zt L
    rw [h.agree v ord (below_top zt) (at_top _ _)]
    exact high _ v

end IU13B1.SmallNames

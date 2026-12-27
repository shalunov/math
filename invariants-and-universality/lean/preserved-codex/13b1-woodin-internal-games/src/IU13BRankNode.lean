import IU13BRankAnalytic

/-! A root bound holds at every active node by internal induction.
For a present node below the bound, the least ordinal that no child
attains is precisely the node's height. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem ancestor (w : words M F) (m : M.Map d F M.omega)
    (t : valid M F d x) (v : present M d x s) (a : M.Map u i M.omega)
    (hi : M.mem i M.omega) (p : M.sub u s) : present M d x u := by
  obtain ⟨j,r,k⟩ := v
  have hu := (w _).mpr ⟨i,hi,a⟩
  have l := (m.2 _ hu).2
  exact ⟨_,l,t u s _ _ hu (pair_domain m r).1 p l r k⟩

theorem parent_high (w : words M F) (m : M.Map d F M.omega)
    (t : valid M F d x) (hβ : M.mem β M.omegaOne) (u : child M M.omega s v)
    (h : high M M.omega d x v β) : high M M.omega d x s β := by
  have e : present M d x s := by
    obtain ⟨_,_,hn,_,p,_,g⟩ := u
    exact ancestor w m t h.node p hn g
  exact high.build w m hβ e (fun _ i => ⟨v,u,h.lower w m hβ i⟩)

theorem below_root (w : words M F) (m : M.Map d F M.omega)
    (t : valid M F d x) (hβ : M.mem β M.omegaOne)
    (no : ¬high M M.omega d x M.empty β) :
    ∀ s, ¬high M M.omega d x s β := by
  have a : ∀ n, M.mem n M.omega → ∀ s, M.Map s n M.omega → ¬high M M.omega d x s β := by
    refine M.induct (push M.omega (push d (push x (M.env β))))
      (fun u => ∀ s, M.Map s (u 0) (u 1) → ¬ high M (u 1) (u 2) (u 3) s (u 4))
      (by repeat first | apply dHigh | apply ZFCModel.D.graph | apply ZFCModel.D.neg | apply ZFCModel.D.imp |
            apply ZFCModel.D.every | apply ZFCModel.D.neg) ?_ ?_
    · intro s m h
      change M.Map s M.empty M.omega at m
      have eq : s = M.empty :=
        M.laws.ext _ _ (fun i => ⟨fun e => by
          obtain ⟨j,k,_⟩ := m.1 i e
          exact (M.laws.empty_spec _ k).elim,fun e => (M.laws.empty_spec _ e).elim⟩)
      exact no (eq ▸ h)
    · intro n hn ih s q h
      change M.Map s (M.succ n) M.omega at q
      obtain ⟨v,g,k⟩ := restrict_map q
        (show M.sub n (M.succ n) from fun _ e => (M.mem_succ _ _).mpr (.inl e))
      exact ih v g (parent_high w m t hβ ⟨n,_,hn,rfl,g,q,k⟩ h)
  intro s h
  obtain ⟨_,r,_⟩ := h.node
  obtain ⟨n,hn,k⟩ := (w _).mp (pair_domain m r).1
  exact a n hn s k h

def exactHeight (M : ZFCModel.{u}) (o d x s ρ : M.obj) :=
  high M o d x s ρ ∧ ¬∃ v, child M o s v ∧ high M o d x v ρ

theorem height_exists (w : words M F) (m : M.Map d F M.omega)
    (hβ : M.mem β M.omegaOne) (node : present M d x s) (no : ¬high M M.omega d x s β) :
    ∃ ρ, M.mem ρ β ∧ exactHeight M M.omega d x s ρ := by
  obtain ⟨B,p⟩ := M.cut β (push M.omega (push d (push x (M.env s))))
    (fun a => ¬∃ v, child M (a 1) (a 4) v ∧ high M (a 1) (a 2) (a 3) v (a 0))
    (by unfold child
        repeat first | apply dHigh | apply ZFCModel.D.graph | apply ZFCModel.D.sub |
          apply ZFCModel.D.succEq | apply ZFCModel.D.some | apply ZFCModel.D.both |
          apply ZFCModel.D.atom | apply ZFCModel.D.neg)
  change ∀ ρ, M.mem ρ B ↔ M.mem ρ β ∧ ¬∃ v, child M M.omega s v ∧ high M M.omega d x v ρ at p
  have ne : B ≠ M.empty := by
    intro e
    apply no
    refine high.build w m hβ node ?_
    intro γ u
    exact Classical.byContradiction fun h => nonempty_set ((p γ).mpr ⟨u,h⟩) e
  obtain ⟨ρ,hρ,l⟩ := M.laws.foundation _ ne
  obtain ⟨k,t⟩ := (p _).mp hρ
  refine ⟨ρ,k,high.build w m ((first M).1.1.1 _ hβ _ k) node ?_,t⟩
  intro γ g
  exact Classical.byContradiction fun a =>
    l γ g ((p _).mpr ⟨(first M).1.1.2.1 _ hβ _ k _ g,a⟩)

theorem exactHeight.threshold {ρ : M.obj} (w : words M F) (m : M.Map d F M.omega)
    (hρ : M.mem ρ M.omegaOne) (hβ : M.mem β M.omegaOne)
    (a : exactHeight M M.omega d x s ρ) :
    high M M.omega d x s β ↔ β = ρ ∨ M.mem β ρ := by
  constructor
  · intro h
    rcases (first M).1.1.2.2 _ _ hβ hρ with z|z|z
    · exact .inl z
    · exact .inr z
    · exact (a.2 (h.next z)).elim
  · rintro (rfl|l)
    · exact a.1
    · exact a.1.lower w m hρ l

end Height
end IU13B.ModelBT.Wadge.Rank

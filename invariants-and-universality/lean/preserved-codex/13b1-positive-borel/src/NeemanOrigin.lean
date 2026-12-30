import IU13BWHit
import NeemanAnchor

/-! The invariant carried from P₀. Only regularity and ω < β₀ are used.
It passes through an actual common lower segment and the subsequent
anticollapse, even when the transitive collapse does not satisfy ZFC. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P N θ H A D e φ F B j : M.obj}

def SourceClosed (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ A e, M.Map e M.omega A → M.Onto e M.omega A → M.isTrans A →
    M.mem A X ∧ M.mem e X

theorem regular_limit (cf : M.Cofinality θ θ) (w : M.mem M.omega θ) :
    ∀ i, M.mem i θ → M.mem (M.succ i) θ := by
  intro i hi
  obtain ⟨j,hj,ij⟩ := larger (show M.InfiniteCard θ from ⟨cf.1,.inr w⟩) hi
  have s : M.sub (M.succ i) j := by
    intro x hx
    exact ((M.mem_succ _ _).mp hx).elim (cf.1.1.2.1 _ hj _ ij _) (fun u => u.symm ▸ ij)
  rcases ord_compare (next_ordinal (ord_mem cf.1.1 hi)) (ord_mem cf.1.1 hj) with a|a
  · have eq : j = M.succ i := M.laws.ext _ _ fun z => ⟨a z,s z⟩
    exact eq ▸ hj
  exact cf.1.1.1 _ hj _ a

private theorem subset_bound (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) (m : M.Map e M.omega A) (o : M.Onto e M.omega A)
    (sub : M.sub D A) (s : M.sub D (M.app H θ)) : M.mem D (M.app H θ) := by
  obtain ⟨R,r⟩ := M.relate M.omega θ (push e (push D (M.env H)))
    (fun v => ∀ x, M.atPair (v 2) (v 0) x → M.mem x (v 3) →
      ∃ T, M.atPair (v 4) (v 1) T ∧ M.mem x T) (by sets16410)
  change M.Rel M.omega θ R (fun i b => ∀ x, M.atPair e i x → M.mem x D →
    ∃ T, M.atPair H b T ∧ M.mem x T) at r
  obtain ⟨f,mf,p⟩ := select r (by
    intro i iw
    by_cases t : M.mem (M.app e i) D
    · obtain ⟨a,ha,sa⟩ := (h.2 _ (at_top _ _) _).mp (s _ t)
      have l := regular_limit cf w _ ha
      refine ⟨_,l,fun x ix _ => ⟨_,(h.1.choose_spec.2 _ (below_top l)).2,?_⟩⟩
      rw [←map_at m ix]
      exact (h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,sa⟩
    exact ⟨_,w,fun x ix xd => (t ((map_at m ix).symm ▸ xd)).elim⟩)
  have b : ∃ b, M.mem b θ ∧ ∀ i, M.mem i M.omega → M.mem (M.app f i) b := by
    by_contra bad
    apply cf.2.2 _ w
    refine ⟨f,mf,fun x hx => ?_⟩
    by_contra no
    exact bad ⟨x,hx,fun i iw => (cf.1.1.2.2 _ _ hx (mf.2 _ iw).1).elim
      (fun t => (no ⟨_,iw,.inl t⟩).elim) (fun t => t.elim
        (fun q => (no ⟨_,iw,.inr q⟩).elim) id)⟩
  obtain ⟨b,hb,t⟩ := b
  refine (h.2 _ (at_top _ _) _).mpr ⟨_,hb,fun x xd => ?_⟩
  obtain ⟨i,iw,rfl⟩ := o _ (sub _ xd)
  obtain ⟨T,ft,u⟩ := p _ iw _ (m.2 _ iw).2 xd
  rw [←map_at h.1.choose_spec ft] at u
  exact h.mono cf.1.1 (below_top hb) (t _ iw) _ u

theorem initial_source (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) : SourceClosed M (M.app H θ) := by
  intro A e m onto tr
  have sub : M.sub A (M.app H θ) := by
    intro x ax
    by_contra bad
    obtain ⟨T,t⟩ := M.cut A (M.env (M.app H θ)) (fun s => ¬ M.mem (s 0) (s 1)) (by sets16410)
    change ∀ z, M.mem z T ↔ M.mem z A ∧ ¬ M.mem z (M.app H θ) at t
    obtain ⟨z,zt,l⟩ := M.laws.foundation T (nonempty_set ((t _).mpr ⟨ax,bad⟩))
    obtain ⟨za,no⟩ := (t _).mp zt
    refine no (subset_bound cf w h m onto (tr _ za) ?_)
    intro i iz
    by_contra n
    exact l _ iz ((t _).mpr ⟨tr _ za _ iz,n⟩)
  have a := subset_bound cf w h m onto (fun t (tA : M.mem t A) => tA) sub
  have ωx := (h.2 _ (at_top _ _) _).mpr ⟨_,w,h.ordinals cf.1.1 (below_top w)⟩
  obtain ⟨U,u⟩ := M.map_space M.omega A
  exact ⟨a,h.trans cf.1.1 (at_top _ _) _ (Lift.rank_tuples cf.1.1
    (regular_limit cf w) h ωx a u) _ ((u _).mpr m)⟩

theorem source_below (r : RegularCut M X φ F B) (h : Fragment M X)
    (w : M.mem M.omega φ) (c : SourceClosed M X) : SourceClosed M B := by
  intro A e m o t
  obtain ⟨a,v⟩ := c A e m o t
  exact r.source h w a v m o t

theorem source_mono (c : SourceClosed M B) (sub : M.sub B P) : SourceClosed M P := by
  intro A e m o t
  obtain ⟨a,v⟩ := c A e m o t
  exact ⟨sub _ a,sub _ v⟩

end IU13B1.Neeman

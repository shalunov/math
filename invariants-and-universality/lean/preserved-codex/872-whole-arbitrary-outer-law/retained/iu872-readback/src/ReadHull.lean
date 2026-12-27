import ReadClosed

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {K L T : V}

theorem fits_all : h.Fits M.zero h.tape := by
  have si : M.Sub M.N M.N := fun _ e => e
  have opn := h.window_open (B:=h.tape) h.ind.1 ⟨fun _ e => e,fun _ _ _ e _ => e⟩
  obtain ⟨P,sp,ep⟩ := h.coin_core si opn.1 opn.2
  obtain ⟨O,co,eo⟩ := h.coin_lift si (h.coin_zero_cap sp)
  refine ⟨O,co,?_⟩
  intro t ht
  obtain ⟨x,fx,tx⟩ := h.read_array si ht
  exact (eo _).mpr ⟨ht,x,(ep _).mpr ⟨h.space_iff.mpr fx,fun _ e _ => e⟩,tx⟩

def Thin (T k K : V) := ∃ P, M.App T k P ∧ M.Sub K P

theorem thin_iff (et : h.CapGraph T) (hk : M.E k M.N) : Thin (M:=M) T k K ↔ h.Fits k K :=
  ⟨fun ⟨_,e,s⟩ => ⟨_,((et _ _).mp e).2,s⟩,fun ⟨_,e,s⟩ => ⟨_,(et _ _).mpr ⟨hk,e⟩,s⟩⟩

def Hull (T A k O : V) := h.CapOpen O ∧ M.Sub A O ∧
  ∀ K, h.ClosedIn K → M.Sub K O → (∀ t, M.E t K → ¬ M.E t A) → Thin (M:=M) T k K

theorem closed_pair (ck : h.ClosedIn K) (cl : h.ClosedIn L) :
    ∃ U, h.ClosedIn U ∧ ∀ t, M.E t U ↔ M.E t K ∨ M.E t L := by
  obtain ⟨U,e⟩ := h.sep h.tape (fun t => M.E t K ∨ M.E t L) (by zf_form)
  have eu (t) : M.E t U ↔ M.E t K ∨ M.E t L :=
    ⟨fun u => ((e _).mp u).2,fun v => (e _).mpr ⟨v.elim (ck.1 _) (cl.1 _),v⟩⟩
  refine ⟨U,⟨fun _ u => ((e _).mp u).1,?_⟩,eu⟩
  intro t ht no
  obtain ⟨i,hi,wi⟩ := ck.2 t ht (fun v => no ((eu _).mpr (.inl v)))
  obtain ⟨j,hj,wj⟩ := cl.2 t ht (fun v => no ((eu _).mpr (.inr v)))
  obtain ⟨n,hn,ni,nj⟩ := h.take_max hi hj
  exact ⟨n,hn,fun y hy s v => ((eu _).mp v).elim
    (wi _ hy (same_cut s ni)) (wj _ hy (same_cut s nj))⟩

theorem hull_exists (et : h.CapGraph T) (sa : M.Sub A h.tape) (hk : M.E k M.N) :
    ∃ O, h.Hull T A k O := by
  refine h.nat_ind (fun k => ∃ O, h.Hull T A k O)
    (by unfold Hull ClosedIn CapOpen Thin Same IsFun Sub; zf_form) ?_ ?_ hk
  · refine ⟨h.tape,h.window_open h.ind.1 ⟨fun _ e => e,fun _ _ _ e _ => e⟩,sa,?_⟩
    intro K ck _ _
    obtain ⟨P,cp,s⟩ := h.fits_all
    exact ⟨P,(et _ _).mpr ⟨h.ind.1,cp⟩,fun _ e => s _ (ck.1 _ e)⟩
  rintro i hi ⟨O,opn,sub,minimal⟩
  have hs := h.ind.2 _ hi
  by_cases b : ∃ K, h.ClosedIn K ∧ M.Sub K O ∧ (∀ t, M.E t K → ¬ M.E t A) ∧
      ¬ h.Fits (M.succ i) K
  · obtain ⟨K,ck,sk,dk,big⟩ := b
    obtain ⟨P,ep⟩ := h.sep O (fun x => ¬ M.E x K) (by zf_form)
    have op : h.CapOpen P := by
      refine h.cap_near (fun _ e => opn.1 _ ((ep _).mp e).1) ?_
      intro x xp
      obtain ⟨xo,xk⟩ := (ep _).mp xp
      obtain ⟨j,hj,wj⟩ := h.whole_eventual opn xo
      obtain ⟨l,hl,wl⟩ := ck.2 _ (opn.1 _ xo) xk
      obtain ⟨n,hn,jn,ln⟩ := h.take_max hj hl
      exact ⟨n,hn,fun y hy s => (ep _).mpr ⟨wj _ jn _ hy s,wl _ hy (same_cut s ln)⟩⟩
    refine ⟨P,op,fun _ e => (ep _).mpr ⟨sub _ e,fun v => dk _ v e⟩,?_⟩
    intro L cl sl dl
    obtain ⟨U,cu,eu⟩ := h.closed_pair ck cl
    obtain ⟨Q,tq,sq⟩ := minimal U cu
      (fun _ e => ((eu _).mp e).elim (sk _) (fun f => ((ep _).mp (sl _ f)).1))
      (fun _ e => ((eu _).mp e).elim (dk _) (dl _))
    exact (h.thin_iff et hs).mpr (h.closed_halve ck cl
      (fun _ e f => ((ep _).mp (sl _ f)).2 e) ((et _ _).mp tq).2
      (fun _ e => sq _ ((eu _).mpr (.inl e))) (fun _ e => sq _ ((eu _).mpr (.inr e))) big)
  exact ⟨O,opn,sub,fun K ck sk dk => (h.thin_iff et hs).mpr
    (Classical.byContradiction fun f => b ⟨K,ck,sk,dk,f⟩)⟩

def Screen (T A k B : V) := (∃ n, M.E n M.N ∧ h.Window n B) ∧
  (∃ P, M.App T k P ∧ ∀ x, M.E x A → ¬ M.E x B → M.E x P) ∧
  ∀ K, h.ClosedIn K → M.Sub K B → (∀ t, M.E t K → ¬ M.E t A) → Thin (M:=M) T k K

theorem screen_exists (et : h.CapGraph T) (sa : M.Sub A h.tape) (hk : M.E k M.N) :
    ∃ B, h.Screen T A k B := by
  obtain ⟨O,opn,so,small⟩ := h.hull_exists et sa hk
  obtain ⟨n,P,hn,cp,close⟩ := h.coin_approx_prefix opn.1 opn.2 hk
  obtain ⟨B,eb⟩ := h.sep h.tape (h.Whole O n) (by unfold Whole Same; zf_form)
  have sb : M.Sub B O := by
    intro t e
    obtain ⟨ht,w⟩ := (eb _).mp e
    exact h.whole_here ht w
  refine ⟨B,⟨n,hn,fun _ e => ((eb _).mp e).1,fun _ e _ hy s =>
    (eb _).mpr ⟨hy,h.whole_shift s ((eb _).mp e).2⟩⟩,⟨P,(et _ _).mpr ⟨hk,cp⟩,?_⟩,
    fun K ck sk => small _ ck (fun _ e => sb _ (sk _ e))⟩
  intro x xa no
  apply Classical.byContradiction
  intro np
  apply no
  refine (eb _).mpr ⟨sa _ xa,?_⟩
  intro y hy same
  obtain ⟨c,fc,cx⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp (sa _ xa))
  apply close x (so _ xa) np y hy c fc cx
  intro w cw
  obtain ⟨i,v,hi,_,rfl⟩ := fc.1 _ cw
  exact (same i hi v).mp (cx _ cw)

end
end IU872.ZF.Ops.Model


import ReadPositive

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R X W f g : V}

def PathIn (X W j x w : V) := M.IsFun w M.N M.N ∧ M.App w M.zero j ∧
  ∀ n i c, M.App w n i → M.App w (M.succ n) c →
    M.App X i c ∧ M.App W c x ∧ ∀ b, M.E b c → M.App X i b → ¬ M.App W b x

theorem path_exists (pr : h.Pruned R X W j O) (hx : M.E x h.tape) (no : ¬ M.E x O) :
    ∃ w, PathIn (M:=M) X W j x w := by
  obtain ⟨y,hy,_⟩ := h.const_stream h.ind.1
  have hj := h.node_nat (pr.root y hy)
  let p := fun i c => M.App W i x → M.App X i c ∧ M.App W c x
  have tot (i) (hi : M.E i M.N) : ∃ c, M.E c M.N ∧ p i c := by
    by_cases b : M.App W i x
    · obtain ⟨c,a,d⟩ := pr.step x hx no i hi b
      obtain ⟨_,_,_,e⟩ := (pr.tree _ _).mp a
      exact ⟨c,h.node_nat e,fun _ => ⟨a,d⟩⟩
    exact ⟨_,h.ind.1,fun e => (b e).elim⟩
  obtain ⟨f,ff,ef⟩ := h.least_map M.N p (by unfold p; zf_form) tot
  obtain ⟨w,fw,ew⟩ := h.function M.N M.N (M.Iterate f j) (by unfold Iterate; zf_form) (by
    intro n hn
    obtain ⟨i,hi,ii⟩ := h.iter_total ff hj hn
    exact ⟨i,hi,ii,fun _ _ e => h.iter_unique ff hn e ii⟩)
  have wz := (ew _ _).mpr ⟨h.ind.1,hj,h.iter_zero f hj⟩
  have step (n i c) (a : M.App w n i) (b : M.App w (M.succ n) c) : M.App f i c := by
    obtain ⟨hn,hi,d⟩ := (ew _ _).mp a
    obtain ⟨l,hl,fl,_⟩ := ff.2 _ hi
    obtain rfl := h.app_unique fw b ((ew _ _).mpr ⟨h.ind.2 _ hn,hl,h.iter_step ff hn d fl⟩)
    exact fl
  have good (n) (hn : M.E n M.N) : ∀ i, M.App w n i → M.App W i x := by
    refine h.nat_ind (fun n => ∀ i, M.App w n i → M.App W i x) (by zf_form) ?_ ?_ hn
    · exact fun _ e => h.app_unique fw wz e ▸ pr.start x hx no
    intro m hm ih c mc
    obtain ⟨i,_,mi,_⟩ := fw.2 _ hm
    exact ((ef _ _ (step _ _ _ mi mc)).1 (ih _ mi)).2
  refine ⟨w,fw,wz,?_⟩
  intro n i c a b
  obtain ⟨u,l⟩ := ef _ _ (step _ _ _ a b)
  have e := u (good _ (h.app_mem fw a).1 _ a)
  exact ⟨e.1,e.2,fun _ bc ib v => l _ bc (fun _ => ⟨ib,v⟩)⟩

theorem path_nodes (pr : h.Pruned R X W j O) (pw : PathIn (M:=M) X W j x w)
    (wn : M.App w n i) :
    ∃ y, h.Node i n y ∧ ∀ m, M.E m n → ∀ c, M.App w (M.succ m) c → h.Node c (M.succ m) y := by
  obtain ⟨Y,ey⟩ := h.node_table
  let p := fun n => ∀ i, M.App w n i → ∃ y, M.App Y i (M.op n y) ∧
    ∀ m, M.E m n → ∀ c, M.App w (M.succ m) c → M.App Y c (M.op (M.succ m) y)
  have pp : p n := by
    refine h.nat_ind p (by unfold p; zf_form) ?_ ?_ (h.app_mem pw.1 wn).1
    · intro a za
      obtain rfl := h.app_unique pw.1 za pw.2.1
      obtain ⟨y,hy,_⟩ := h.const_stream h.ind.1
      exact ⟨_,(ey _ _ _).mpr (pr.root y hy),fun _ e => (h.empty e).elim⟩
    intro l hl ih b lb
    obtain ⟨a,_,la,_⟩ := pw.1.2 _ hl
    obtain ⟨v,va,old⟩ := ih a la
    obtain ⟨l',y,dy,dy'⟩ := (pr.tree _ _).mp (pw.2.2 _ _ _ la lb).1
    obtain ⟨rfl,s⟩ := h.node_unique ((ey _ _ _).mp va) dy
    refine ⟨_,(ey _ _ _).mpr dy',?_⟩
    intro m ml c mc
    rcases h.succ.mp ml with e|rfl
    · have le : M.Sub (M.succ m) l := fun _ f => (h.succ.mp f).elim
        (fun a => (h.nat_props hl).2 _ e _ a) (fun eq => eq.symm ▸ e)
      exact (ey _ _ _).mpr (h.node_change ((ey _ _ _).mp (old _ e _ mc)) dy.2.1 (same_cut s le))
    · exact h.app_unique pw.1 lb mc ▸ (ey _ _ _).mpr dy'
  obtain ⟨y,d,e⟩ := pp _ wn
  exact ⟨y,(ey _ _ _).mp d,fun _ a _ b => (ey _ _ _).mp (e _ a _ b)⟩

end
end IU872.ZF.Ops.Model


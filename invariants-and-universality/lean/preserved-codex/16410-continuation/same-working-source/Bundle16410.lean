import TotalGraphs16410
import ModelOrder16410
/-! Internal coding of axis labels and König's bound for a power set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {δ k c θ D F : M.obj}
macro "ev16410" : tactic => `(tactic|
  with_reducible repeat first | apply DF.ev
                              | apply DP.sub
                              | apply DP.inj
                              | assumption
                              | apply DP.eqN
                              | apply DP.ltN
                              | apply DP.leN
                              | apply DP.allN
                              | apply DP.exN
                              | apply DN.const
                              | apply DN.read
                              | apply DN.next
                              | apply DN.up
                              | apply DF.valN
                              | apply DP.mem
                              | apply DP.eq
                              | apply DP.atPair
                              | apply DP.equi
                              | apply DP.graph
                              | apply DP.product
                              | apply DP.both
                              | apply DP.either
                              | apply DP.iff
                              | apply DP.neg
                              | apply DP.imp
                              | apply DP.some
                              | apply DP.every
                              | apply DF.here
                              | apply DF.input
                              | apply DF.const
                              | apply DF.up
                              | apply DF.ordered
                              | apply DF.pair
                              | apply DF.succ
                              | apply DN.add
                              | apply DN.mul
                              | apply DF.here1
                              | apply DF.input1
                              | apply DF.here2
                              | apply DF.input2
                              | apply DF.here3
                              | apply DF.input3
                              | apply DF.here4
                              | apply DF.input4
                              | apply DF.here5
                              | apply DF.input5
                              | apply DF.here6
                              | apply DF.input6
                              | apply DF.here7
                              | apply DF.input7
                              | apply DF.here8
                              | apply DF.input8
                              | apply DF.here9
                              | apply DF.input9)
theorem inf_sub {A : M.obj} (h : M.InfiniteCard A) : M.sub M.omega A :=
  h.2.elim (fun e => e.symm ▸ (show M.sub M.omega M.omega from fun _ x => x))
    (fun e => h.1.1.1 _ e)

theorem room {a : M.obj} (h : M.InfiniteCard k) (u : M.mem a k) :
    ∃ b, M.mem b k ∧ M.sub (M.succ a) b := by
  obtain ⟨b,v,w⟩ := larger h u
  exact ⟨b,v,fun z t => ((M.mem_succ a z).mp t).elim
    (fun p => h.1.1.2.1 _ v _ w _ p) (fun e => e.symm ▸ w)⟩

theorem pack (hδ : M.InfiniteCard δ) (p : M.Equinum (M.power δ) k) (u : M.AtMost D δ)
    (codes : ∀ f, M.mem f F → M.Map f D k) : M.AtMost F k := by
  obtain ⟨A,a⟩ := M.cartesian D δ
  obtain ⟨B,b⟩ := M.cartesian δ δ
  have low := trans (product_bound a b u (M.refl_bound δ)) (square hδ b)
  obtain ⟨g,hg,j⟩ := sym_bound p
  let bit (f i x) := M.mem x (M.ev g (M.ev f i))
  obtain ⟨r,h⟩ := M.defineRel F (M.power A) (fun f t =>
    ∀ i x, M.mem i D → M.mem x δ → (M.atPair t i x ↔ bit f i x))
    (by unfold bit; ev16410)
  refine trans (disjoint_codes h ?_ ?_) (trans (power_mono low) (small_of_equinum p))
  · intro f _
    obtain ⟨t,e⟩ := M.defineSet A (fun z => ∃ i x, z=M.ordered i x ∧ bit f i x)
      (by unfold bit; ev16410)
    refine ⟨t,(M.laws.power_spec _ _).mpr (fun _ m => ((e _).mp m).1),?_⟩
    intro i x m w
    constructor
    · intro l
      obtain ⟨_,i',x',v,q⟩ := (e _).mp l
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
      exact q
    · exact fun q => (e _).mpr ⟨(a _).mpr ⟨i,x,m,w,rfl⟩,i,x,rfl,q⟩
  · intro f l t mf ml _ ef el
    have hf := codes _ mf
    have hl := codes _ ml
    apply M.map_ext hf hl
    intro i mi
    rw [← ev_map hf mi,← ev_map hl mi]
    have m := ev_mem hf mi
    have n := ev_mem hl mi
    apply ev_inj hg j m n
    apply M.laws.ext
    intro x
    exact ⟨fun q => ((ef i x mi ((M.laws.power_spec _ _).mp (ev_mem hg m) _ q)).symm.trans
      (el i x mi ((M.laws.power_spec _ _).mp (ev_mem hg m) _ q))).mp q,
      fun q => ((el i x mi ((M.laws.power_spec _ _).mp (ev_mem hg n) _ q)).symm.trans
      (ef i x mi ((M.laws.power_spec _ _).mp (ev_mem hg n) _ q))).mp q⟩

theorem konig (hδ : M.InfiniteCard δ) (hk : M.InfiniteCard k) (p : M.Equinum (M.power δ) k)
    (h : M.Cofinality c k) : M.mem δ c := by
  rcases ord_compare hδ.1.1 h.1.1 with u|u
  · exfalso
    obtain ⟨f,m,t⟩ := h.2.1
    obtain ⟨S,s⟩ := M.map_space c k
    obtain ⟨g,b,o⟩ := onto_of_small (pack hδ p (sub_bound u)
      (F := S) (fun _ e => (s _).mp e)) ⟨f,(s f).mpr m⟩
    let miss (i y) := ∀ x, M.mem x (M.succ (M.ev f i)) → ¬M.ev (M.ev g x) i = y
    obtain ⟨r,e⟩ := M.defineRel c k miss (by unfold miss; ev16410)
    obtain ⟨z,v,q⟩ := select e fun i hi => by
      obtain ⟨a,l,d⟩ := room hk (ev_mem m hi)
      exact gap_image (fun j => smaller hk.1 l (trans j (sub_bound d)))
        (fun x => M.ev (M.ev g x) i) (by ev16410)
    obtain ⟨x,hx,ex⟩ := o z ((s _).mpr v)
    obtain ⟨i,hi,w⟩ := t x hx
    apply q _ hi x
    · rw [ev_map m hi,M.mem_succ]; exact w.symm
    · rw [ev_map b hx,ex,ev_map v hi]
  · exact u

theorem cof_inf (hδ : M.InfiniteCard δ) (hk : M.InfiniteCard k) (p : M.Equinum (M.power δ) k)
    (h : M.Cofinality c k) : M.InfiniteCard c := by
  have e := konig hδ hk p h
  exact ⟨h.1,.inr (hδ.2.elim (fun w => w ▸ e) fun w => h.1.1.1 _ e _ w)⟩

theorem next_low (h : M.Next c θ) {a : M.obj} (u : M.mem a θ) : M.AtMost a c := by
  obtain ⟨b,v,e,d⟩ := initial (ord_mem h.1.1 u)
  have low : M.mem b θ := d.elim (fun x => x.symm ▸ u) fun x => h.1.1.1 _ u _ x
  rcases ord_compare (ord_mem h.1.1 h.2.1) v.1 with z|z
  · exact trans (small_of_equinum e) (sub_bound z)
  · rcases h.2.2 _ v z with x|x
    · exact (not_self M _ (x ▸ low : M.mem b b)).elim
    · exact (not_self M _ (h.1.1.1 _ low _ x)).elim

end IU16410.ZFCModel

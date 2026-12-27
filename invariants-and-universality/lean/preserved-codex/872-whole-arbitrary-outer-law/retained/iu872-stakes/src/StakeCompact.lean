import StakeTrace

/-! A closed monochromatic set obtained from the game. The argument
below separates the compactness assertion from the counting assertion. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
variable {T R A C x y n m u v t w z p q s l r : V} {b' : Bool}

variable (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
include str tab

theorem st_color (ht : M.E t h.tape) (all : ∀ n, M.E n M.N → StShadow M A n t) :
    if b' then ¬ M.E t T else M.E t T := by
  obtain ⟨x,hx,agree⟩ := h.st_assemble str tab all
  have ht' := h.tape_sub _ ht
  have near (n) (hn : M.E n M.N) :
      ∃ u v, M.App R u v ∧ M.Same n x u ∧ M.Same n t v ∧ h.Played u v n := by
    obtain ⟨u,v,p,q,bud,tv⟩ := all _ hn
    obtain ⟨e,_,played,_⟩ := (tab _ _ _ _ _).mp bud.1
    exact ⟨u,v,e,agree _ hn _ _ _ _ bud tv,tv,played⟩
  have path : M.App R x t := by
    apply h.st_closed str hx ht'
    intro n hn
    obtain ⟨u,v,e,xu,tv,_⟩ := near n hn
    exact ⟨u,v,e,xu,tv⟩
  have good : h.Played x t M.N := by
    intro i hi
    obtain ⟨u,v,_,xu,tv,played⟩ := near _ (h.ind.2 _ hi)
    exact h.st_play_same (h.ind.2 _ hi) (same_flip xu) (same_flip tv) played _ h.ord_next
  have win := str.won _ _ path
  cases b'
  · change h.StakeWin T x t at win
    rcases win with ⟨_,e⟩|⟨i,hi,_,_,bad⟩
    · exact e
    · exact (bad (good i hi).2).elim
  · change ¬ h.StakeWin T x t at win
    exact fun e => win (.inl ⟨good,e⟩)

theorem st_bound {O : V}
    (opn : ∀ t, M.E t O → ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
      ∀ u, M.E u h.tape → M.Sub c u → M.E u O)
    (cover : ∀ t, M.E t h.tape → (∀ n, M.E n M.N → StShadow M A n t) → M.E t O) :
    ∃ n, M.E n M.N ∧ ∀ t, M.E t h.tape → StShadow M A n t → M.E t O := by
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape (fun n t => StShadow M A n t ∧ ¬ M.E t O)
    (by unfold StShadow Bud Trim Quotes Ledger Same Sub; zf_form)
  apply Classical.byContradiction
  intro no
  have level (n) (hn : M.E n M.N) : ∃ t, M.App D n t := by
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨n,hn,?_⟩
    intro t ht e
    exact Classical.byContradiction fun f => miss ⟨_,(ed _ _).mpr ⟨hn,ht,e,f⟩⟩
  obtain ⟨t,ht,late⟩ := h.dyadic_compact_tape D (fun _ _ e => ((ed _ _).mp e).2.1) level
  have all (n) (hn : M.E n M.N) : StShadow M A n t := by
    obtain ⟨m,s,_,sub,ds,same⟩ := late _ hn _ hn
    obtain ⟨u,v,p,q,bud,sv⟩ := ((ed _ _).mp ds).2.2.1
    obtain ⟨a,d,k,_,_⟩ := h.st_prefix str tab bud hn sub
    exact ⟨u,v,_,_,k,same_join same (same_cut sv sub)⟩
  obtain ⟨n,c,hn,fc,ct,inside⟩ := opn _ (cover _ ht all)
  obtain ⟨m,s,_,_,ds,same⟩ := late _ hn _ hn
  obtain ⟨_,hs,_,so⟩ := (ed _ _).mp ds
  apply so
  apply inside s hs
  intro i hi
  obtain ⟨j,v,hj,_,rfl⟩ := fc.1 _ hi
  exact (same _ hj _).mp (ct _ hi)

def StBank (M : Ops V) (A n B : V) :=
  ∀ c, M.E c B ↔ M.IsFun c n M.two ∧ ∃ x y a d, Bud M A x y n a d ∧ M.Sub c y

omit str tab in
include h in
theorem st_bank (A n : V) : ∃ B, StBank M A n B := by
  obtain ⟨B,e⟩ := h.sep (h.space n M.two)
    (fun c => ∃ x y a d, Bud M A x y n a d ∧ M.Sub c y)
    (by unfold Bud Trim Quotes Ledger Same Sub; zf_form)
  exact ⟨B,fun c => (e _).trans (and_congr h.space_iff Iff.rfl)⟩

theorem st_word (node : Bud M A x y n p q) :
    ∃ c, M.IsFun c n M.two ∧ M.Sub c y := by
  obtain ⟨e,hn,ok,_⟩ := (tab _ _ _ _ _).mp node.1
  obtain ⟨hx,hy⟩ := str.typed _ _ e
  have bit (i v) (hi : M.E i n) (yv : M.App y i v) : M.E v M.two := by
    have h' := (h.nat_props hn).1 _ hi
    obtain ⟨w,_,xw,_⟩ := (h.space_iff.mp hx).2 _ h'
    obtain ⟨a,d,at'⟩ := (ok i hi).2
    obtain ⟨_,_,_,_,_,_,alt⟩ := (h.st_at_next hx hy h' xw yv).mp at'
    rcases alt with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact h.succ.mpr (.inl h.ord_next)
    · exact h.ord_next
  obtain ⟨c,fc,sub⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp hy)
  refine ⟨c,⟨?_,?_⟩,sub⟩
  · intro z hz
    obtain ⟨i,v,hi,_,rfl⟩ := fc.1 _ hz
    exact ⟨i,v,hi,bit _ _ hi (sub _ hz),rfl⟩
  · intro i hi
    obtain ⟨v,_,cv,un⟩ := fc.2 i hi
    exact ⟨v,bit _ _ hi (sub _ cv),cv,un⟩

theorem st_thin {k O : V} (cap : h.PrefixCap k h.tape O)
    (cover : ∀ t, M.E t h.tape → (∀ n, M.E n M.N → StShadow M A n t) → M.E t O) :
    ∃ n B, M.E n M.N ∧ StBank M A n B ∧ M.DPrice k B (h.space n M.two) := by
  obtain ⟨n,hn,all⟩ := h.st_bound str tab cap.2.1 cover
  obtain ⟨B,bank⟩ := h.st_bank A n
  obtain ⟨C,ec⟩ := h.sep (h.space n M.two)
    (fun c => ∀ t, M.E t h.tape → M.Sub c t → M.E t O) (by unfold Sub; zf_form)
  have price := cap.2.2 n hn C (fun c => (ec _).trans (and_congr h.space_iff Iff.rfl))
  have bc : M.Sub B C := by
    intro c hc
    obtain ⟨fc,x,y,p,q,bud,cy⟩ := (bank _).mp hc
    have hy := (str.typed _ _ ((tab _ _ _ _ _).mp bud.1).1).2
    refine (ec _).mpr ⟨h.space_iff.mpr fc,?_⟩
    intro t ht ct
    refine all _ ht ⟨x,y,p,q,bud,?_⟩
    intro i hi v
    obtain ⟨w,_,iw,_⟩ := fc.2 _ hi
    constructor
    · intro tv
      obtain rfl := h.app_unique (h.space_iff.mp ht) (show M.App t i w from ct _ iw) tv
      exact cy _ iw
    · intro yv
      obtain rfl := h.app_unique (h.space_iff.mp hy) (show M.App y i w from cy _ iw) yv
      exact ct _ iw
  obtain ⟨f,inj⟩ := h.dprice_iff.mp price
  have sub : M.Sub (h.prod (h.space k M.two) B) (h.prod (h.space k M.two) C) := by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := h.prod_iff.mp hz
    exact h.op_mem.mpr ⟨hx,bc _ hy⟩
  obtain ⟨g,fg,gf⟩ := h.dyadic_restrict sub inj.1
  exact ⟨n,B,hn,bank,h.dprice_iff.mpr ⟨g,fg,fun _ _ _ e t => inj.2 _ _ _ (gf _ e) (gf _ t)⟩⟩

end
end IU872.ZF.Ops.Model


import ReadBatch

/-! Player II can cover any open set of the initial price using one
internal sequence of legal moves. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {f L T : V}

def CapGraph (T : V) := ∀ p P, M.App T p P ↔ M.E p M.N ∧ h.PrefixCap p h.tape P

def Bans (f T y n B : V) := ∃ j k,
  M.App y n j ∧ M.App f n k ∧ M.App T k B ∧ h.Panel j B

theorem batch_price (cut : h.Cuts f O L) (initial : ∀ k, M.App f M.zero k → h.PrefixCap k h.tape O)
    (hn : M.E n M.N) (nk : M.App f n k)
    (e : ∀ t, M.E t B ↔ M.E t h.tape ∧ h.Batch L O n t) : h.PrefixCap k h.tape B := by
  obtain ⟨m,hm,win⟩ := h.batch_window cut hn e
  have opn := h.window_open hm win
  have sub (t) (tb : M.E t B) : M.E t O := by
    obtain ⟨ht,⟨_,_,ok⟩,_⟩ := (e _).mp tb
    exact h.whole_here ht ok
  rcases h.predecessor hn with rfl|⟨i,hi,rfl⟩
  · exact h.cap_smaller (initial _ nk) (fun _ a => a) opn sub
  obtain ⟨b,_,ib,_⟩ := cut.1.2 _ hi
  obtain ⟨P,cap,p⟩ := (cut.2 _ _ ib).2 _ nk
  exact h.cap_smaller cap (fun _ a => a) opn fun t tb =>
    p t (sub t tb) fun ok => ((e t).mp tb).2.2 i hi rfl ⟨b,ib,ok⟩

theorem ban_cover (ff : M.IsFun f M.N M.N) (tab : h.CapGraph T)
    (initial : ∀ k, M.App f M.zero k → h.PrefixCap k h.tape O) :
    ∃ y, M.E y h.reals ∧ ∀ t, M.E t O → ∃ n B, M.E n M.N ∧ h.Bans f T y n B ∧ M.E t B := by
  obtain ⟨k,_,zk,_⟩ := ff.2 _ h.ind.1
  have opn := h.cap_open (initial k zk)
  obtain ⟨L,cut⟩ := h.cuts_exists ff opn
  let p := fun n j => ∃ U l, M.App f n l ∧ M.App T l U ∧ h.Panel j U ∧
    ∀ t, M.E t U ↔ M.E t h.tape ∧ h.Batch L O n t
  have total (n) (hn : M.E n M.N) : ∃ j, M.E j M.N ∧ p n j := by
    obtain ⟨B,e⟩ := h.sep h.tape (h.Batch L O n) (by unfold Batch StepCore Whole Same; zf_form)
    obtain ⟨m,hm,win⟩ := h.batch_window cut hn e
    obtain ⟨j,hj,panel⟩ := h.panel_exists hm win
    obtain ⟨l,hl,nl,_⟩ := ff.2 _ hn
    exact ⟨j,hj,B,l,nl,(tab _ _).mpr ⟨hl,h.batch_price cut initial hn nl e⟩,panel,e⟩
  obtain ⟨y,fy,ey⟩ := h.least_map M.N p
    (by unfold p Panel Label DigitsRel Enc Batch StepCore Whole Same; zf_form) total
  refine ⟨y,h.space_iff.mpr fy,?_⟩
  intro t to'
  obtain ⟨n,hn,b⟩ := h.batch_hit cut opn to'
  obtain ⟨j,_,nj,_⟩ := fy.2 _ hn
  obtain ⟨B,l,nl,tb,code,eq⟩ := (ey _ _ nj).1
  exact ⟨n,B,hn,⟨j,l,nj,nl,tb,code⟩,(eq _).mpr ⟨opn.1 _ to',b⟩⟩

theorem prefix_union (hk : M.E k M.N) (ff : M.IsFun f M.N (M.pow h.tape))
    (each : ∀ j U p, M.E j M.N → M.App f j U → M.AddTrace k j p →
      h.PrefixCap (M.succ p) h.tape U) :
    ∃ O, h.PrefixCap k h.tape O ∧ ∀ j U, M.App f j U → M.Sub U O := by
  let R := h.space M.N h.tape
  let p := fun j P => ∃ U, M.App f j U ∧ ∀ x, M.E x P ↔ M.E x R ∧
    ∀ t, M.E t h.tape → h.Read M.N t x → M.E t U
  have tot (j) (hj : M.E j M.N) : ∃ P, M.E P (M.pow R) ∧ p j P ∧
      ∀ Q, M.E Q (M.pow R) → p j Q → Q = P := by
    obtain ⟨U,_,ju,un⟩ := ff.2 _ hj
    obtain ⟨l,_,sum,_⟩ := h.add_total hk hj
    obtain ⟨P,co,eq⟩ := h.coin_project (I:=M.N) (fun _ e => e) (each j U l hj ju sum)
    refine ⟨P,h.pow.mpr co.1.1,⟨U,ju,eq⟩,?_⟩
    rintro Q _ ⟨V',jv,eq'⟩
    obtain rfl := un _ jv
    exact h.ext fun _ => (eq' _).trans (eq _).symm
  obtain ⟨g,fg,eg⟩ := h.function M.N (M.pow R) p (by unfold p Read Enc; zf_form) tot
  obtain ⟨W,cw,ew⟩ := h.costCover_countable_union (fun _ e => e) hk fg (by
    intro j P l hj jp sum
    obtain ⟨_,_,U,ju,eq⟩ := (eg _ _).mp jp
    obtain ⟨Q,cq,eq'⟩ := h.coin_project (I:=M.N) (fun _ e => e) (each j U l hj ju sum)
    have e : P = Q := h.ext fun _ => (eq _).trans (eq' _).symm
    exact e.symm ▸ cq)
  obtain ⟨O,co,eo⟩ := h.coin_lift (fun _ e => e) cw
  refine ⟨O,co,?_⟩
  intro j U ju t tu
  obtain ⟨hj,hu⟩ := h.app_mem ff ju
  have ht := h.pow.mp hu _ tu
  obtain ⟨x,fx,tx⟩ := h.read_array (I:=M.N) (fun _ e => e) ht
  have hx := h.space_iff.mpr fx
  obtain ⟨P,_,jp,_⟩ := fg.2 _ hj
  obtain ⟨_,_,U',ju',eq⟩ := (eg _ _).mp jp
  obtain rfl := h.app_unique ff ju ju'
  exact (eo _).mpr ⟨ht,x,(ew _).mpr ⟨j,P,hj,jp,(eq _).mpr ⟨hx,fun _ hu' ux =>
    h.coin_full_unique ht hu' hx tx ux ▸ tu⟩⟩,tx⟩

end
end IU872.ZF.Ops.Model


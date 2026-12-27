import ReadPanel

/-! Each pair of binary histories gets its own place in a geometric
budget. For each round there is a single price valid for every pair,
by the model's bounds on arithmetic pairing. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

include h in
theorem least_map (X : V) (p : V → V → Prop) (fo : M.FO (fun a : V × V => p a.1 a.2))
    (tot : ∀ x, M.E x X → ∃ j, M.E j M.N ∧ p x j) :
    ∃ f, M.IsFun f X M.N ∧ ∀ x j, M.App f x j → p x j ∧ ∀ l, M.E l j → ¬ p x l := by
  obtain ⟨R,_,er⟩ := h.graph X M.N p fo
  let q := fun x j => M.App R x j ∧ ∀ l, M.E l j → ¬ M.App R x l
  have all (x) (hx : M.E x X) : ∃ j, M.E j M.N ∧ q x j ∧ ∀ i, M.E i M.N → q x i → i = j := by
    obtain ⟨a,ha,d⟩ := tot x hx
    obtain ⟨j,hj,rj,sm⟩ := h.cap_min (M.App R x) (by zf_form) ⟨a,ha,(er _ _).mpr ⟨hx,ha,d⟩⟩
    refine ⟨j,hj,⟨rj,sm⟩,?_⟩
    rintro i hi ⟨ri,low⟩
    exact ((h.succ.mp ((h.compare_nat hj hi).resolve_left fun e => low _ e rj)).resolve_left
      fun e => sm _ e ri)
  obtain ⟨f,ff,ef⟩ := h.function X M.N q (by unfold q; zf_form) all
  refine ⟨f,ff,?_⟩
  intro x j xj
  obtain ⟨hx,hj,rj,sm⟩ := (ef _ _).mp xj
  exact ⟨((er _ _).mp rj).2.2,fun l lj a => sm _ lj
    ((er _ _).mpr ⟨hx,(h.nat_props hj).1 _ lj,a⟩)⟩

def Ticket (n x y j : V) := ∃ a b c,
  h.Label (M.succ n) x a ∧ h.Label (M.succ n) y b ∧
  M.Enc h.pairTable a b c ∧ M.Enc h.pairTable n c j

theorem ticket_exists (hn : M.E n M.N) (hx : M.E x h.tape) (hy : M.E y h.tape) :
    ∃ j, M.E j M.N ∧ h.Ticket n x y j := by
  obtain ⟨a,ha,la⟩ := h.label_exists (h.ind.2 _ hn) hx
  obtain ⟨b,hb,lb⟩ := h.label_exists (h.ind.2 _ hn) hy
  let c := h.bp ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨_,(h.bp ⟨n,hn⟩ c).property,a,b,c.val,la,lb,
    h.benc ⟨a,ha⟩ ⟨b,hb⟩,h.benc ⟨n,hn⟩ c⟩

theorem ticket_same (hx : M.E x h.tape) (hy : M.E y h.tape)
    (ht : M.E t h.tape) (hu : M.E u h.tape)
    (a : h.Ticket n x y j) (b : h.Ticket m t u j) :
    n = m ∧ M.Same (M.succ n) x t ∧ M.Same (M.succ n) y u := by
  obtain ⟨_,_,_,la,lb,ac,aj⟩ := a
  obtain ⟨_,_,_,lc,ld,bc,bj⟩ := b
  obtain ⟨rfl,rfl⟩ := h.enc_inj aj bj
  obtain ⟨rfl,rfl⟩ := h.enc_inj ac bc
  exact ⟨rfl,h.label_same hx ht la lc,h.label_same hy hu lb ld⟩

def Allows (k n l : V) := ∀ x y j p, h.Ticket n x y j → M.AddTrace k j p → M.Sub (M.succ p) l

theorem price_schedule (hk : M.E k M.N) :
    ∃ f, M.IsFun f M.N M.N ∧ ∀ n l, M.App f n l → h.Allows k n l := by
  have ex (n) (hn : M.E n M.N) : ∃ l, M.E l M.N ∧ h.Allows k n l := by
    let d := h.brPow M.zero ⟨M.succ n,h.ind.2 _ hn⟩
    obtain ⟨c,hc,bc⟩ := h.dyadic_window_bound d.property d.property
    obtain ⟨w,hw,bw⟩ := h.dyadic_window_bound (h.ind.2 _ hn) hc
    let r := h.stakeAdd ⟨k,hk⟩ ⟨w,hw⟩
    refine ⟨r.val,r.property,?_⟩
    rintro x y j p ⟨a,b,v,⟨⟨_,e,ha⟩,_⟩,⟨⟨_,f,hb⟩,_⟩,ab,nv⟩ sum
    have pow := (h.brPow M.zero).app ⟨M.succ n,h.ind.2 _ hn⟩
    have lt := bw _ _ h.ord_next (bc _ _ (h.app_unique (h.brPow M.zero).rt.1 e pow ▸ ha)
      (h.app_unique (h.brPow M.zero).rt.1 f pow ▸ hb) _ ab) _ nv
    let u : BN M := ⟨j,(h.nat_props hw).1 _ lt⟩
    have e' := h.st_val ⟨k,hk⟩ u sum
    have sub : stakeLe (h.bs u) (⟨w,hw⟩ : BN M) := h.restrict_succ hw lt
    have ok := (h.st_left ⟨k,hk⟩).mpr sub
    rw [h.st_succ] at ok
    rw [e']
    exact ok
  obtain ⟨f,ff,ef⟩ := h.least_map M.N (h.Allows k)
    (by unfold Allows Ticket Label DigitsRel Enc AddTrace Sub; zf_form) ex
  exact ⟨f,ff,fun _ _ e => (ef _ _ e).1⟩

end
end IU872.ZF.Ops.Model


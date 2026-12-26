import IU622Tree
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

theorem val_ext {x y : M.obj} (hx : (native M).Map x M.omega M.two)
    (hy : (native M).Map y M.omega M.two) (e : ∀ i, val M x i = val M y i) : x = y := by
  have eq : realOf M x = realOf M y := congrArg tape (funext e)
  exact (cantor_real hx).symm.trans ((congrArg cantor eq).trans (cantor_real hy))

theorem branch_inj {W x y : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two)
    (hy : (native M).Map y M.omega M.two) (e : branchCode M W x = branchCode M W y) : x = y := by
  have a : branch M W x = branch M W y :=
    (real_cantor _).symm.trans ((congrArg (realOf M) e).trans (real_cantor _))
  have b : ∀ n : N M, addr M x n = addr M y n := by
    apply D.ind (r:=fun n => addr M x n = addr M y n)
    · unfold addr stack; fx
    · exact (addr_eq _).mpr (fun i h => (lt0 i h).elim)
    intro n h
    have t : path M W x n = path M W y n := by unfold path; rw [h]
    rw [addr_s,addr_s,h,← split_bit d hx n,← split_bit d hy n,a,t]
  exact val_ext hx hy (fun i => (addr_eq _).mp (b _) i (next i))

theorem branch_cont {W x y : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two)
    (hy : (native M).Map y M.omega M.two) {n : N M}
    (h : IU622.Agree (native M) x y n.v) :
    IU622.Agree (native M) (branchCode M W x) (branchCode M W y) n.v := by
  have a : addr M x n = addr M y n := by
    apply (addr_eq _).mpr
    have e := (cantor_graph (realOf M x)).fun_eq
    have f' := (cantor_graph (realOf M y)).fun_eq
    rw [cantor_real hx] at e
    rw [cantor_real hy] at f'
    rw [e,f']
    apply (agree_bits n).mp
    rwa [cantor_real hx,cantor_real hy]
  apply (agree_bits n).mpr
  intro i hi
  rw [branch_read d hx (tll hi ((path_chain d hx).size n)),
    branch_read d hy (tll hi ((path_chain d hy).size n))]
  unfold path; rw [a]

def CantorDomain (M : Model.{u}) (C : M.obj) :=
  ∀ x, M.mem x C ↔ (native M).Map x M.omega M.two

theorem image_copy {W C : M.obj} (hc : CantorDomain M C) (d : Dense (M:=M) W) :
    ∃ P, IU622.CantorCopy (native M) C P ∧
      ∀ y, M.mem y P ↔ ∃ x, M.mem x C ∧ y = branchCode M W x := by
  obtain ⟨F,hF⟩ := IU823FO.replace C
    (f:=fun r => M.ordered r (branchCode M W r)) (by apply V.ord; fo; apply branch_v <;> fo)
  have m : (native M).Map F C C := by
    apply (IU622.graph_iff (zf M) _ _ _).mp
    constructor
    · intro z hz
      obtain ⟨x,hx,e⟩ := (hF _).mp hz
      exact ⟨_,_,hx,e⟩
    · intro x hx
      refine ⟨_,(hc _).mpr (cantor_ok (branch M W x)),(hF _).mpr ⟨x,hx,rfl⟩,?_⟩
      intro y hy
      obtain ⟨z,_,q⟩ := (hF _).mp hy
      obtain ⟨rfl,t⟩ := op_inj q
      exact t
  have eq : ∀ x, M.mem x C → (native M).app F x = branchCode M W x :=
    fun x hx => (IU622.value (zf M) m (x:=x) (y:=branchCode M W x) ((hF _).mpr ⟨x,hx,rfl⟩)).2.symm
  obtain ⟨P,hP,_⟩ := IU622.internal_image (zf M) m
  refine ⟨P,⟨F,⟨m,?_,?_⟩,hP⟩,?_⟩
  · intro x y hx hy e
    rw [eq x hx,eq y hy] at e
    exact branch_inj d ((hc _).mp hx) ((hc _).mp hy) e
  · intro x hx n hn
    refine ⟨n,hn,?_⟩
    intro y hy e
    rw [eq x hx,eq y hy]
    exact branch_cont d ((hc _).mp hx) ((hc _).mp hy) (n:=⟨n,hn⟩) e
  · intro y
    exact (hP y).trans (exists_congr fun x => and_congr_right fun hx => by rw [eq _ hx,eq_comm])

def decode (M : Model.{u}) (C W y : M.obj) :=
  pick M.empty fun x => M.mem x C ∧ y = branchCode M W x

theorem decode_v {a : Γ → M.obj} (c : V A f) (w : V A g) (y : V A a) :
    V A (fun v => decode M (f v) (g v) (a v)) := by
  unfold decode
  apply V.pick (r:=fun v x => M.mem x (f v) ∧ a v = branchCode M (g v) x)
  · fo
  · apply D.and
    · fo
    · exact y.up.eq (branch_v w.up (V.last _))

theorem decode_eq {C W y : M.obj} (hc : CantorDomain M C) (d : Dense (M:=M) W)
    (h : ∃ x, M.mem x C ∧ y = branchCode M W x) :
    M.mem (decode M C W y) C ∧ y = branchCode M W (decode M C W y) := by
  obtain ⟨x,hx,rfl⟩ := h
  have k : decode M C W (branchCode M W x) = x := by
    apply pick_spec ⟨hx,rfl⟩
    exact fun z e => branch_inj d ((hc _).mp e.1) ((hc _).mp hx) e.2.symm
  rw [k]; exact ⟨hx,rfl⟩

/-- Finite bounding inside M, for predicates given in the pure language. -/
theorem uniform {P : N M → N M → Prop}
    (defin : D (base M).up.up (fun v => P (asN M v.1.2) (asN M v.2)))
    (rise : ∀ i j k, j ≤ k → P i j → P i k)
    (m : N M) (each : ∀ i, i < m → ∃ j, P i j) :
    ∃ j, ∀ i, i < m → P i j := by
  have main : ∀ n : N M, n ≤ m → ∃ j, ∀ i, i < n → P i j := by
    apply D.ind (r:=fun n => n ≤ m → ∃ j, ∀ i, i < n → P i j)
    · apply D.imp
      · fd
      apply D.exN
      apply D.allN
      apply D.imp
      · fd
      apply D.pull (B:=(base M).up.up) (r:=fun v => ((v.1.1,v.2),v.1.2)) defin
      intro t h
      rcases h with rfl|⟨u,g,rfl⟩
      · exact .inr ⟨_,.inl rfl,rfl⟩
      rcases g with rfl|⟨u,g,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,.inr ⟨_,g,rfl⟩,rfl⟩
    · exact fun _ => ⟨0,fun i h => (lt0 i h).elim⟩
    · intro n ih h
      obtain ⟨j,g⟩ := ih (.inr (Sle.mp h))
      obtain ⟨k,e⟩ := each n (Sle.mp h)
      refine ⟨plus j k,?_⟩
      intro i hi
      rcases ltS.mp hi with rfl|a
      · exact rise i _ _ (leQ _ _) e
      · exact rise i _ _ (leP _ _) (g _ a)
  exact main m (refl _)

end IU622F

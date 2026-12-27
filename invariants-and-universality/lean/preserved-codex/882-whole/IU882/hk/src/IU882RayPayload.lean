import IU882RayLaw
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


theorem respond (p : Fn M) (a : Inside p) (b : Inside x) :
    ∃ q : Fn M, Inside q ∧ Follows False x p q := by
  let r := fun i h => x (cp (cp i h) (p i))
  let t := fun i h => cp h (cp (p i) (r i h))
  let H := iter 0 t
  have s : Step t := fun i j => j.cp (((FnV.fixed a).call i).cp
    ((FnV.fixed b).call ((i.cp j).cp ((FnV.fixed a).call i))))
  have e : Inside H := by
    apply graph_exists; apply Num.iter (Num.const _) (by fd); apply s <;> fd
  let q := fun i => r i (H i)
  have d : Inside q := by
    obtain ⟨_,k⟩ := a.repr
    obtain ⟨_,l⟩ := b.repr
    obtain ⟨_,m⟩ := e.repr
    unfold q r; rw [k,l,m]
    apply graph_exists; fd
  have u := hist_calc a d e (iter_zero _ s) (iter_succ _ s)
  exact ⟨q,d,fun i => by rw [ite_eq_right (not_false),u]⟩

def send (r : Real M) (n : N M) := cp 0 (cp (cp n (bit r n)) 0)
theorem sendIn (r : Real M) : Inside (send r) := by
  apply graph_exists; unfold send bit; fd
theorem sent (r : Real M) (n i) : look (send r n) i = cp n (bit r n) := by
  rw [send,look,lo_cp,hi_cp,pred0,zcut,pop,iter_zero _ (s:=fun _ x => hi x)
    (fun _ h => h.hi),lo_cp]

def valid (r : Real M) (x : N M) := lo x = 0 → hi (hi x) = bit r (lo (hi x))
theorem faithful (r : Real M) (h : Inside y) (i) : valid r (path (send r) y i) := by
  have u := (rdChain (sendIn r) h).internal
  let W := rounds (send r) y
  apply D.ind (r:=fun n => i < lo (W n) → valid r (look (W n) i)) _ _ _ (S i)
    (tll (next i) ((rdChain (sendIn r) h).size _))
  · obtain ⟨_,l⟩ := u.repr
    unfold W valid bit; rw [l]; fw
  · unfold W; rw [rd0 (sendIn r) h,lo_zero]; exact fun k => (lt0 _ k).elim
  · intro n ih
    unfold W at *
    rw [rdS (sendIn r) h]
    intro a
    rw [painted a]
    split
    next b =>
      rw [painted b]
      split
      next c => exact ih c
      next => simp only [valid,sent,lo_cp,hi_cp,imp_self]
    next => exact fun k => (nz ((lo_cp _ _).symm.trans k)).elim

def addr (x : N M) := cp (lo x) (lo (hi x))
theorem delivered (r : Real M) (h : Inside y) (n) :
    ∃ i, addr (path (send r) y i) = cp 0 n := by
  let w := rounds (send r) y n
  have e := increase w 0 (send r n)
  have k := trans e (increase _ 1 (y n))
  rw [show paint (paint w 0 (send r n)) 1 (y n) = rounds (send r) y (S n) from
    (rdS (sendIn r) h _).symm] at k
  refine ⟨lo w,?_⟩
  rw [path,(rdChain (sendIn r) h).readout k,rdS (sendIn r) h,← (before _ 1 (y n)).2 _ e,
    painted e,ite_eq_right (ir _),sent,addr,lo_cp,hi_cp,lo_cp]

theorem payload (r : Real M) (h : Inside y) : TLe r (raw (path (send r) y)) := by
  let x := path (send r) y
  have k := reads_path (pathIn (sendIn r) h)
  let P := fun i n => addr (x n) = cp 0 i
  let a := fun i => pick 0 (Machine.Smallest (P i))
  have l (i) : Machine.Smallest (P i) (a i) := by
    have d : D (base M) (fun z => P i (asN M z)) := by
      obtain ⟨_,e⟩ := (show Inside x from k.1).repr
      unfold P addr; rw [e]; fd
    obtain ⟨v,b⟩ := Machine.least d (delivered r h i)
    unfold a; rw [pick_spec b (fun _ u => u.eq b)]; exact b
  have c : Computes (bit (raw x)) a := by
    have z := k.ap Computes.ident.right
    apply (ceq (z.left.pair z.right.left) ((Computes.kon 0).pair Computes.ident.left)
      (Computes.kon 0) (Computes.kon 1)).search
    intro i
    have w := l i
    unfold Machine.Smallest P addr x at w
    constructor
    · simp only [lo_cp,hi_cp,w.1,ite_true]
    · intro j e
      simp only [lo_cp,hi_cp,ite_eq_right (w.2 j e)]
      exact nz
  apply (k.ap c).right.right.cong
  intro i
  obtain ⟨f,g⟩ := cp_inj (l i).1
  exact (faithful r h (a i) f).trans (congrArg (bit r) g)
end IU882.Ray

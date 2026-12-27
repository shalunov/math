import DefAlgebra16410
/-! A definable successor operation for the constructible hierarchy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b : X → M.obj} {A R k x : M.obj}

def plot (M : ZFCModel.{0}) (A R : M.obj) :=
  sep M A fun x => ∃ s, M.mem s (seq M A) ∧ M.ev s M.empty=x ∧ M.mem s R

theorem plot_iff (M : ZFCModel.{0}) (A R x) : M.mem x (plot M A R) ↔
    M.mem x A ∧ ∃ s, M.mem s (seq M A) ∧ M.ev s M.empty=x ∧ M.mem s R :=
  sep_iff (by stage16410) _

theorem plot_df (u : DF C a) (v : DF C b) :
    DF C (fun z => plot M (a z) (b z)) := by
  have w := (seq_df u).up.up
  have r := v.up.up
  apply sep_df u (fun z y => ∃ s, M.mem s (seq M (a z)) ∧ M.ev s M.empty=y ∧ M.mem s (b z))
  · stage16410
  intro;stage16410

def nextLevel (M : ZFCModel.{0}) (A : M.obj) :=
  image M (M.power A) (alg M A (seq M A)) (fun R _ => plot M A R)

theorem plot_bin (M : ZFCModel.{0}) (A) : Bin M (fun R _ => plot M A R) :=
  fun u _ => plot_df (DF.const _ _) u

theorem nextLevel_df (u : DF C a) :
    DF C (fun z => nextLevel M (a z)) :=
  image_df (op := fun z R _ => plot M (a z) R) (power_df u) (alg_df u (seq_df u))
    (plot_df u.up.up.up DF.here1) (fun _ => plot_bin _ _)

theorem nextLevel_bound (h : M.InfiniteCard k) (w : M.AtMost A k) :
    M.AtMost (nextLevel M A) k :=
  image_bound (plot_bin _ _) h (alg_bound h w)

theorem plot_mem (u : M.mem R (alg M A (seq M A))) : M.mem (plot M A R) (nextLevel M A) :=
  (image_iff (plot_bin M A) _).mpr ⟨(M.laws.power_spec _ _).mpr
    (fun y hy => ((plot_iff M A R y).mp hy).1),_,_,u,u,rfl⟩

theorem nextLevel_sub (u : M.mem x (nextLevel M A)) : M.sub x A :=
  (M.laws.power_spec _ _).mp ((image_iff (plot_bin M A) _).mp u).1

def var (M : ZFCModel.{0}) (n) := M.ordered M.empty n
def par (M : ZFCModel.{0}) (y) := M.ordered M.one y
theorem var_mem (A : M.obj) (h : M.mem x M.omega) : M.mem (var M x) (terms M A) :=
  (terms_iff M _ _).mpr (.inl ⟨x,h,rfl⟩)
theorem par_mem (h : M.mem x A) : M.mem (par M x) (terms M A) :=
  (terms_iff M _ _).mpr (.inr ⟨x,h,rfl⟩)
theorem val_var (M : ZFCModel.{0}) (s n) : val M s (var M n)=M.ev s n := by
  simp [val,var,part_ok]
theorem val_par (M : ZFCModel.{0}) (s y) : val M s (par M y)=y := by
  have e : M.one ≠ M.empty := M.succ_ne _
  simp [val,par,part_ok,e]

theorem simple (h : M.mem x A) : ∃ s, M.mem s (seq M A) ∧ M.ev s M.empty=x := by
  obtain ⟨s,m,p⟩ := M.func M.omega A (fun _ => x) (DF.const _ _) (fun _ _ => h)
  exact ⟨s,(seq_iff M A s).mpr m,p _ M.laws.infinity.1.1⟩

theorem self_mem (M : ZFCModel.{0}) (A) : M.mem A (nextLevel M A) := by
  have l := var_mem A M.laws.infinity.1.1
  let R := atom M true (seq M A) (var M M.empty) (var M M.empty)
  have e : A=plot M A R := by
    apply M.laws.ext
    intro x; rw [plot_iff]
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    obtain ⟨s,m,r⟩ := simple h
    exact ⟨s,m,r,(atom_iff M true _ _ _ s).mpr ⟨m,rfl⟩⟩
  exact Eq.mp (congrArg (fun Z => M.mem Z (nextLevel M A)) e.symm) (show M.mem (plot M A R) (nextLevel M A) from plot_mem (atom_mem _ true l l))

theorem sub_next (h : M.isTrans A) : M.sub A (nextLevel M A) := by
  intro x hx
  let R := atom M false (seq M A) (var M M.empty) (par M x)
  have e : x=plot M A R := by
    apply M.laws.ext
    intro z; rw [plot_iff]
    constructor
    · intro u
      obtain ⟨s,m,r⟩ := simple (h _ hx _ u)
      refine ⟨h _ hx _ u,s,m,r,(atom_iff M false _ _ _ s).mpr ⟨m,?_⟩⟩
      simpa only [Bool.false_eq_true,ite_false,val_var,val_par,r] using u
    rintro ⟨_,s,_,r,m⟩
    have t := ((atom_iff M false _ _ _ s).mp m).2
    simpa only [Bool.false_eq_true,ite_false,val_var,val_par,r] using t
  rw [e]; exact plot_mem (atom_mem _ false (var_mem A M.laws.infinity.1.1) (par_mem hx))

theorem next_trans (h : M.isTrans A) : M.isTrans (nextLevel M A) :=
  fun _ hx y hy => sub_next h y (nextLevel_sub hx _ hy)
end IU16410.Construct

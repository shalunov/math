import GateFrame1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}
variable (p : GateFrame M a b Y)

def Graded (a F W : ZFSet.{u}) :=
  ∀ i ∈ omega, ∀ j ∈ omega, pair i j ∈ W → ∀ x ∈ a, ∀ y ∈ a,
    pair i x ∈ F → pair j y ∈ F → y ∈ x

def Evaluates (Y W L R A : ZFSet.{u}) :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∃ S ∈ Y, GateLaw omega W L R S (· ∈ x) (· ∈ y) ∧
    (∅ ∈ S ↔ pair x y ∈ A)

def Programmed (a Y V T A : ZFSet.{u}) :=
  ∃ W ∈ V, ∃ L ∈ V, ∃ R ∈ V, ∃ F ∈ T, Graded a F W ∧ Evaluates Y W L R A

theorem Graded.order (h : Graded a F W) (f : IsFunc omega a F) : CircuitOrder W := by
  have g (x) : ∀ i : ↥(omega.{u}), pair i.val x ∈ F →
      Acc (fun m n : ↥(omega.{u}) => pair n.val m.val ∈ W) i := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro i t
      refine .intro i ?_
      intro j k
      obtain ⟨y,l,_⟩ := f.2 j.val j.property
      exact ih y (h _ i.property _ j.property k _ (pair_mem_prod.mp (f.1 t)).2
        _ (pair_mem_prod.mp (f.1 l)).2 t l) j l
  constructor
  intro i
  obtain ⟨x,l,_⟩ := f.2 i.val i.property
  exact g x i l

include U p in
set_option maxHeartbeats 5200000 in
theorem programmed_set :
    ∃ Z ∈ M, ∀ A, A ∈ Z ↔ A ∈ M ∧ A ⊆ prod Y Y ∧ Programmed a Y p.V p.T A := by
  obtain ⟨V,q⟩ := U.power (U.prod p.pow.1 p.pow.1)
  let Z := ZFSet.sep (Programmed a Y p.V p.T) V
  have w := ((((two p.mat.1 p.ranks.1).cons p.am).cons p.pow.1).cons p.wm).cons
    (U.down p.wm omega_zero)
  have zm : Z ∈ M := coded U q.1 w (by
    unfold Programmed Graded Evaluates GateLaw
    space_def U w
    all_goals exact input.up.up.up.up.up.up.up)
  refine ⟨Z,zm,fun A => ?_⟩
  exact mem_sep.trans ((and_congr_left (fun _ => q.2 _)).trans and_assoc)

include p in
theorem programmed_bit (f : IsFunc (prod Y Y) Y D)
    (h : Programmed a Y p.V p.T A)
    (k : ∀ x ∈ Y, ∀ y ∈ Y, pair x y ∈ A ↔ ∃ t ∈ Y, pair (pair x y) t ∈ D ∧ n ∈ t) :
    CodedBit M Y D n := by
  obtain ⟨W,w,L,l,R,r,F,g,m,e⟩ := h
  obtain ⟨wm,ws⟩ := (p.mat.2 _).mp w
  obtain ⟨lm,ls⟩ := (p.mat.2 _).mp l
  obtain ⟨rm,rs⟩ := (p.mat.2 _).mp r
  refine ⟨_,wm,_,lm,_,rm,m.order ((p.ranks.2 _).mp g).2,ws,ls,rs,?_⟩
  intro x i y j
  obtain ⟨S,s,d,b⟩ := e _ i _ j
  obtain ⟨sm,ss⟩ := (p.pow.2 _).mp s
  refine ⟨_,sm,ss,d,fun t h => (b.trans (k _ i _ j)).trans ?_⟩
  exact ⟨fun ⟨_,_,l,t⟩ => func_single f l h ▸ t,
    fun m => ⟨_,(pair_mem_prod.mp (f.1 h)).2,h,m⟩⟩

end IU1634.Internal

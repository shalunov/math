import SharpActualEMFormulaReads
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {L n e r : V.obj}

/-- Correctness persists in every further extension preserving the
active rows. The ordinary address assignment need not be coded in V. -/
def ReadsFormula (G : SharpEMDecoder V) (L e i : V.obj)
    (φ : Formula) (t : Nat → V.obj) : Prop :=
  ∀ {H m f g}, Program V G.P H m f g → Keeps V L e H f →
    ∀ {A W C E S a}, sharpEMTicketFrame V A W C E S → V.Map a V.omega W →
      (V.atPair S (root V f g i) a ↔
        sharpClassSat V.mem (fun z => V.mem z W) (fun j => V.app a (t j)) φ)

/-- The de Bruijn shift sends a newly bound variable to zero and
increases every previously supplied internal address by one. -/
private theorem raised {a b W y : V.obj} (t : Nat → V.obj) (tw : ∀ j, V.mem (t j) V.omega)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W) (pb : sharpAssignmentPush V a b y) :
    (fun j => V.app b (push V.empty (fun k => V.succ (t k)) j)) =
      push y (fun j => V.app a (t j)) := by
  funext j
  cases j with
  | zero => exact map_at bm pb.1
  | succ j => exact map_at bm (pb.2 _ _ _ (tw j) rfl (am.2 _ (tw j)).2)

/-- Compile a finite ordinary formula on top of an arbitrary internal
program. No external induction is performed on the retained program. -/
theorem Program.compile (p : Program V G.P L n e r) (φ : Formula)
    (t : Nat → V.obj) (tw : ∀ j, V.mem (t j) V.omega) :
    ∃ H m f g i, Program V G.P H m f g ∧ Keeps V L e H f ∧
      V.mem i H ∧ ReadsFormula G H f i φ t := by
  induction φ generalizing L n e r t with
  | eq j k =>
    obtain ⟨f,g,q,keep,row⟩ := p.addAtom (by decide) (by decide)
      (emCompiler_sharp_eq_mask V) (tw j) (tw k)
    refine ⟨_,_,_,_,n,q,keep,selfSucc _ _,?_⟩
    intro H m F R ext more A W C E S a frame am
    exact ext.equality p.bound (tw j) (tw k) (more.row (selfSucc _ _) row) frame am
  | mem j k =>
    obtain ⟨f,g,q,keep,row⟩ := p.addAtom (by decide) (by decide)
      (emCompiler_sharp_mem_mask V) (tw j) (tw k)
    refine ⟨_,_,_,_,n,q,keep,selfSucc _ _,?_⟩
    intro H m F R ext more A W C E S a frame am
    exact ext.membership p.bound (tw j) (tw k) (more.row (selfSucc _ _) row) frame am
  | bot =>
    obtain ⟨f,g,q,keep,row⟩ := p.addAtom (by decide) (by decide)
      (emCompiler_sharp_mem_mask V) (tw 0) (tw 0)
    refine ⟨_,_,_,_,n,q,keep,selfSucc _ _,?_⟩
    intro H m F R ext more A W C E S a frame am
    exact (ext.membership p.bound (tw 0) (tw 0) (more.row (selfSucc _ _) row) frame am).trans
      ⟨IU16410.not_self V _,False.elim⟩
  | imp φ ψ first second =>
    obtain ⟨H,m,F,R,i,q,old,ih,left⟩ := first p t tw
    obtain ⟨K,l,B,J,j,u,mid,jk,right⟩ := second q t tw
    obtain ⟨f,g,z,keep,row⟩ := u.addImp (mid.sub _ ih) jk
    refine ⟨_,_,_,_,l,z,old.trans (mid.trans keep),selfSucc _ _,?_⟩
    intro X v U Z ext more A W C E S a frame am
    exact (ext.imp u.bound (q.index ih) (u.index jk) (more.row (selfSucc _ _) row) frame am).trans
      (imp_congr (left ext (mid.trans (keep.trans more)) frame am)
        (right ext (keep.trans more) frame am))
  | all φ body =>
    let shift := push V.empty (fun j => V.succ (t j))
    have sw : ∀ j, V.mem (shift j) V.omega := by
      intro j
      cases j with
      | zero => exact V.laws.infinity.1.1
      | succ j => exact V.laws.infinity.1.2 _ (tw j)
    obtain ⟨H,m,F,R,i,q,old,ih,read⟩ := body p shift sw
    obtain ⟨f,g,z,keep,edge⟩ := q.addAll ih
    refine ⟨_,_,_,_,m,z,old.trans keep,selfSucc _ _,?_⟩
    intro X v U Z ext more A W C E S a frame am
    rw [ext.forallAt ((more.reads _ _ _ (selfSucc _ _)).mp edge) frame am]
    have atTrial (y b : V.obj) (bm : V.Map b V.omega W) (pb : sharpAssignmentPush V a b y) :
        V.atPair S (root V U Z i) b ↔
          sharpClassSat V.mem (fun z => V.mem z W) (push y (fun j => V.app a (t j))) φ := by
      rw [← raised t tw am bm pb]
      exact read ext (keep.trans more) frame bm
    constructor
    · intro hit y yw
      obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yw am
      exact (atTrial _ _ bm pb).mp (hit _ yw b bm pb)
    · exact fun sat y yw b bm pb => (atTrial _ _ bm pb).mpr (sat y yw)

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode

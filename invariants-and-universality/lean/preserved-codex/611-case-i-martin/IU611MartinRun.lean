import IU611MartinModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- A causal response is computable from a single coded lookup table
and its opponent stream. The table uses the model's own finite words. -/
open IU823FO

theorem graphApp {u : Fn (machine M)} (h : Graph u x) (i : Num M) :
    M.app x i.v = (u i).v :=
  (IU611.val (IU611.graph (mapOfGraph h)) ((h _).mpr ⟨i,rfl⟩)).2.symm

def readWord (w : Num M) := graphOf (look w)
theorem wordInside (w : Num M) : Inside (look w) := by
  apply graph_exists
  apply IU823FO.Num.look (IU823FO.Num.const _)
  exact IU823FO.Num.norm (V.root _)

theorem wordVar {w : α → Num M} {A : Ctx (machine M) α} (hw : IU823FO.Num A w) :
    V A (fun a => readWord (w a)) :=
  FnV.graph (t:=fun a => look (w a)) (hw.up.look (IU823FO.Num.norm (V.last _)))

def response (M : Sets.{u}) [ZF M] (f : M.obj) (i : Num M) :=
  IU823FO.val (machine M) (read (machine M) f (readWord (hi i))) (lo i)

theorem responseInside (f : M.obj) : Inside (response M f) := by
  apply graph_exists
  have d := IU823FO.Num.norm (V.root (machine M))
  exact IU823FO.Num.val ((V.const f).rd (wordVar d.hi)) d.lo

theorem tapeGraph (r : Tape M) : real M (graphOf (bit r)) = r := by
  have h := bitIn r
  unfold real
  rw [h.graph.fun_eq]
  exact Real.by_bit fun i => (h.bit_tape i).trans (bit_bool _ _)

theorem causalResponse {first : Bool} (hb : Space M B) (hf : M.Map f B B)
    (hs : Causal M B f first) (r : Tape M)
    (e : TLe (code (response M f)) r) :
    TLe (real M (M.app f (graphOf (bit r)))) r := by
  have hr := bitIn r
  have hx := (hb _).mpr (mapOfGraph hr.graph)
  have high := codeRead (responseInside f) e
  have o := Computes.self hr
  have d : Computes (bit r) (fun i => tab (S i) (bit r)) :=
    Computes.tab (r:=fun _ => bit r) Computes.ident.succ (o.ap Computes.ident.right)
  have p : Computes (bit r)
      (IU823FO.val (machine M) (M.app f (graphOf (bit r)))) := by
    refine (high.ap (Computes.ident.pair d)).cong (fun i => ?_)
    unfold response
    rw [hi_cp,lo_cp]
    let w := tab (S i) (bit r)
    have hw := (wordInside w).graph
    have hy := (hb _).mpr (mapOfGraph hw)
    unfold readWord
    rw [read_eq (IU611.graph hf) hy]
    have a := graphOfMap ((hb _).mp (hf.2 _ hy).1)
    have b := graphOfMap ((hb _).mp (hf.2 _ hx).1)
    apply N.ext
    rw [← graphApp a,← graphApp b]
    apply hs _ i.ok _ _ hy hx
    intro j hj
    have k : M.mem j (M.succ i.v) := by
      cases first
      · exact hj
      exact succMem.mpr (.inl hj)
    let l : Num M := ⟨j,omegaTrans M _ (S i).ok _ k⟩
    exact (graphApp hw l).trans ((congrArg N.v (look_tab hr (n:=S i) (i:=l) k)).trans
      (graphApp hr.graph l).symm)
  exact p.bool.cong fun i => (p.1.bit_tape i).symm

/-- Code a stream of Baire reals by a single internal real. -/
def rows (M : Sets.{u}) [ZF M] (f : M.obj) (i : Num M) :=
  IU823FO.val (machine M) (read (machine M) f (lo i).v) (hi i)

theorem rowInside (f : M.obj) : Inside (rows M f) := by
  apply graph_exists
  have d := IU823FO.Num.norm (V.root (machine M))
  exact IU823FO.Num.val ((V.const f).rd d.lo.v) d.hi

theorem joinedBound (hf : GraphOn M f M.omega) :
    ∃ r : Tape M, ∀ i, M.mem i M.omega → TLe (real M (M.app f i)) r := by
  let r := code (rows M f)
  refine ⟨r,fun i hi => ?_⟩
  let n : Num M := ⟨i,hi⟩
  have k := codeRead (rowInside f) (TLe.refl r)
  have p : Computes (bit r) (IU823FO.val (machine M) (M.app f i)) := by
    refine (k.ap ((Computes.kon n).pair Computes.ident)).cong (fun j => ?_)
    unfold rows
    rw [lo_cp,hi_cp,read_eq hf n.ok]
  exact p.bool.cong fun j => (p.1.bit_tape j).symm

end IU611.Martin

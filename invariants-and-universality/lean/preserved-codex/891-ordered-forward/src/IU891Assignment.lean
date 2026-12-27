import IU891SupportReadback

/-! One internal graph for the chosen positions, on the original
output labels. All active entries have the required parameter bounds
and are distinct, including those in separate target blocks. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

variable {F : M.obj}

def sourceIndex (W T : Word M) (F x : M.obj) := asN M (read M (randomTable W T F) x)
def pickSite (W T : Word M) (F x : M.obj) :=
  M.ordered (sourceIndex W T F x).v (supplier W T F (sourceIndex W T F x) x).v
def randomAssignment (W T : Word M) (F : M.obj) :=
  graphOn M (sites T) (pickSite W T F)

theorem pickSiteV (W T : Word M) (F : M.obj) : V (base M) (pickSite W T F) := by
  have k := Num.norm ((V.const (randomTable W T F)).rd (V.root M))
  exact k.v.ord (supplierV W T F k (V.root M)).v

theorem source_eq (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    sourceIndex W T F (M.ordered j.v t) = randIndex W T F j t := by
  rw [sourceIndex,(random_bound r h).1,asN_v]

theorem entry_read (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    let k := randIndex W T F j t
    entry (randomAssignment W T F) j t =
      M.ordered k.v (supplier W T F k (M.ordered j.v t)).v := by
  dsimp only
  rw [entry,randomAssignment,rd_graph (pickSiteV _ _ _) (site_in h),pickSite,source_eq r h]

theorem which_eq (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    whichBlock (randomAssignment W T F) j t = randIndex W T F j t := by
  rw [whichBlock,entry_read r h,fst_pair,asN_v]

theorem category_eq (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.cat j) : whichCat (categoryTable W T F) j = catIndex W T F j := by
  rw [whichCat,(category_bound r h).1,asN_v]

def ActiveSite (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) :=
  let k := randIndex W T F j t
  M.mem k.v W.tags ∧ M.mem (M.ordered j.v t) (participants W T F k)

theorem picked_site (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (a : ActiveSite W T F j t) :
    let R := randomAssignment W T F
    entry R j t = M.ordered (whichBlock R j t).v (whichRow R j t) ∧
    M.atPair R (M.ordered j.v t) (entry R j t) ∧
    W.site (whichBlock R j t) (whichRow R j t) ∧
    TLe (W.par (whichBlock R j t) (whichRow R j t)) (T.par j t) := by
  have d := supplier_property ad r (random_bound r h).2.2.1 a.1 h a.2
  have p : M.atPair (randomAssignment W T F) (M.ordered j.v t) (entry (randomAssignment W T F) j t) := by
    apply (mem_graph _ (pickSiteV W T F) _).mpr
    refine ⟨_,site_in h,?_⟩
    rw [entry,randomAssignment,rd_graph (pickSiteV _ _ _) (site_in h)]
  dsimp only
  refine ⟨?_,p,?_⟩
  · rw [which_eq r h,whichRow,entry_read r h,snd_pair]
  · rw [which_eq r h,whichRow,entry_read r h,snd_pair]
    exact ⟨d.1,d.2.1⟩

theorem picked_distinct (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (g : T.site i s) (a : ActiveSite W T F j t) (b : ActiveSite W T F i s)
    (e : entry (randomAssignment W T F) j t = entry (randomAssignment W T F) i s) :
    j = i ∧ t = s := by
  rw [entry_read r h,entry_read r g] at e
  obtain ⟨c,d⟩ := op_inj (M:=M) e
  have f := N.ext c
  have v := b.2
  rw [← f] at v d
  have eq := suppliers_distinct ad r (random_bound r h).2.2.1 a.1 a.2 v (N.ext d)
  obtain ⟨u,w⟩ := op_inj (M:=M) eq
  exact ⟨N.ext u,w⟩

theorem random_before_category (ad : AD M)
    (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site i s) (g : T.cat j) (a : ActiveSite W T F i s)
    (b : W.cat (catIndex W T F j)) (l : i < j) :
    randIndex W T F i s < catIndex W T F j := by
  have d := supplier_property ad r (random_bound r h).2.2.1 a.1 h a.2
  rcases split_lt (randIndex W T F i s) (catIndex W T F j) with u|u
  · exact u
  rcases u with e|e
  · exact (b.2 (e.symm ▸ a.1)).elim
  · exact (forbidden_supplier r d.1 h g l (category_bound r g).2.2 e d.2.2).elim

end IU891.Ordered

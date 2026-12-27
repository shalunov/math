import IU891Outcomes

/-! A simultaneous, definable choice of the shortest prefix for every
label on the original output word. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {W T : Word M} {w : Table M} {F Y f t : M.obj}

def Through (w : Table M) (n : N M) (Y f : M.obj) (k : N M) :=
  ∃ g, Maps M (tuples w k) Y g ∧ Factors w n f k g

theorem throughD (w : Table M) (n : N M) (Y : M.obj) {a : Γ → N M} {b : Γ → M.obj}
    (e : V A b) (d : Num A a) : D A (fun x => Through w n Y (b x) (a x)) := by
  apply D.ex
  apply D.and
  · have aux {a b : Γ × M.obj → M.obj} (v : V A.up a) (u : V A.up b) :
        D A.up (fun t => Maps M (a t) Y (b t)) := by unfold Maps; fo <;> first | exact u.up | exact u.up.up | exact v.up | exact v.up.up
    exact aux (tuplesV w d.up) (V.last _)
  apply IU882.dBig
  exact (e.up.up.rd (V.last _)).eq ((V.last A).up.rd (truncV d.up.up (V.last _)))

def firstEnd (w : Table M) (n : N M) (Y f : M.obj) (k : N M) :=
  Through w n Y f (S k) ∧ ∀ i, i ≤ k → ¬ Through w n Y f i

def lastIndex (w : Table M) (n : N M) (Y f : M.obj) :=
  pick (0 : N M) (firstEnd w n Y f)

theorem indexV (w : Table M) (n : N M) (Y : M.obj) {a : Γ → M.obj} (e : V A a) :
    Num A (fun x => lastIndex w n Y (a x)) := by
  apply Num.pick
  have d := Num.norm (V.last A)
  apply D.and (throughD w n Y e.up d.s)
  apply D.allN
  have i := Num.norm (V.last A.up)
  exact (i.le d.up).imp (throughD w n Y e.up.up i).neg

theorem selected_end (h : ∃ k, EndsAt w n Y f y k) :
    EndsAt w n Y f y (lastIndex w n Y f) := by
  obtain ⟨k,u⟩ := h
  have z : firstEnd w n Y f k :=
    ⟨⟨_,u.2.1,u.2.2.1⟩,fun _ l ⟨g,m,e⟩ => u.2.2.2.2 _ l g m e⟩
  have eq : lastIndex w n Y f = k := by
    apply pick_spec z
    intro j t
    apply anti
    · exact (total j k).resolve_right (fun lt => t.2 _ (Sle.mpr lt) z.1)
    · exact (total k j).resolve_right (fun lt => z.2 _ (Sle.mpr lt) t.1)
  rwa [eq]

def catOutput (W T : Word M) (F : M.obj) (j : N M) := observed W F (coord T.w T.n j)
def randOutput (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) :=
  observed W F (position T.w T.n j t)

theorem observedV (W : Word M) (F : M.obj) {a : Γ → M.obj} (d : V A a) :
    V A (fun x => observed W F (a x)) :=
  vgraph (V.const _) (d.up.rd ((V.const _).rd (V.last _)))

def catIndex (W T : Word M) (F : M.obj) (j : N M) :=
  lastIndex W.w W.n (IU882.Q M) (catOutput W T F j)
def randIndex (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) :=
  lastIndex W.w W.n (degrees M) (randOutput W T F j t)

theorem catIndexV (W T : Word M) (F : M.obj) {a : Γ → N M} (d : Num A a) :
    Num A (fun x => catIndex W T F (a x)) :=
  indexV _ _ _ (observedV W F (vgraph (V.const _) ((V.last _).rd d.up.v)))

theorem randIndexV (W T : Word M) (F : M.obj) {a : Γ → N M} {b : Γ → M.obj}
    (d : Num A a) (e : V A b) : Num A (fun x => randIndex W T F (a x) (b x)) :=
  indexV _ _ _ (observedV W F
    (vgraph (V.const _) (((V.last _).rd d.up.v).rd e.up)))

def categoryTable (W T : Word M) (F : M.obj) :=
  graphOn M T.n.v (fun x => (catIndex W T F (asN M x)).v)
def randomTable (W T : Word M) (F : M.obj) :=
  graphOn M (cross M T.n.v M.omega)
    (fun x => (randIndex W T F (asN M (first M x)) (second M x)).v)

theorem category_bound (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.cat j) :
    read M (categoryTable W T F) j.v = (catIndex W T F j).v ∧
    M.atPair (categoryTable W T F) j.v (catIndex W T F j).v ∧
    EndsAt W.w W.n (IU882.Q M) (catOutput W T F j) (baseClass M) (catIndex W T F j) := by
  have d := (catIndexV W T F (Num.norm (V.root M))).v
  refine ⟨?_,?_,selected_end (category_last r h)⟩
  · rw [categoryTable,rd_graph d h.1,asN_v]
  · exact (mem_graph _ d _).mpr ⟨_,h.1,by rw [asN_v]⟩

theorem random_bound (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    read M (randomTable W T F) (M.ordered j.v t) = (randIndex W T F j t).v ∧
    M.atPair (randomTable W T F) (M.ordered j.v t) (randIndex W T F j t).v ∧
    EndsAt W.w W.n (degrees M) (randOutput W T F j t)
      (degree (T.par j t)) (randIndex W T F j t) := by
  have d := (randIndexV W T F (Num.norm (IU881.firstV (V.root M))) (secondV (V.root M))).v
  have ht : M.mem t M.omega := by
    have u : M.mem t (read M T.indices j.v) := h.2.2
    rcases (T.random _ h.1 h.2.1).parameters.1 with e|e
    · rwa [e] at u
    · exact Slots.nat_sub ⟨_,e⟩ t u
  have b := in_cross (show M.mem j.v T.n.v from h.1) ht
  refine ⟨?_,?_,selected_end (random_last r h)⟩
  · rw [randomTable,rd_graph d b,fst_pair,snd_pair,asN_v]
  · exact (mem_graph _ d _).mpr ⟨_,b,by rw [fst_pair,snd_pair,asN_v]⟩

end IU891.Ordered

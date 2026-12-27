import F323Bound
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable {m : N M} {F T u L : M.obj} {K : M.obj → M.obj}

/-- Only the consequences of the actual CE321 mixed equality rule used below. -/
structure Classifier (M : Model.{u}) (m : N M) (e L : M.obj) (K : M.obj → M.obj) : Prop where
  definable : CE321.Definable M K
  kernel : ∀ w, Kernel (actual m w) (K w)
  stay : ∀ w v, Tuple M m.v w → Tuple M m.v v → shape M m.v v = shape M m.v w →
    Hits M m.v m.v w v (K w) → ans M e L m.v w = ans M e L m.v v
  compare : ∀ w v, Tuple M m.v w → Tuple M m.v v → ans M e L m.v w = ans M e L m.v v →
    ∃ R, Link (actual m w) (actual m v) R ∧ Sound M (K w) (K v) R ∧ Hits M m.v m.v w v R

def idx (u : M.obj) (ht : M.mem t T) (w : M.obj) : Tag M T u :=
  ⟨t,ht,actual (ar M u t) w,rfl⟩

theorem classifier (h : Forward M T u F e) (ht : M.mem t T) :
    ∃ K, Classifier M (ar M u t) e (read M F t) K := by
  obtain ⟨Q,J,G,P,S,_,_,test,_,_⟩ := h
  have book := S.convert
  refine ⟨fun w => kern M (pullK M T Q G) (idx u ht w),?_,fun w => book.kernel (idx u ht w),?_,?_⟩
  · intro Δ A f d
    change V _ (fun x => read M (pullK M T Q G) (M.ordered t (shape M (ar M u t).v (f x))))
    shp
  · intro w v p q eq hit
    let i := idx u ht w
    have l : Presents i.X w := ⟨p,rfl⟩
    have r : Presents i.X v := ⟨q,eq⟩
    exact (test i i w v l r).mpr ((S.raw (i:=i) (j:=i) l r).mp ⟨_,book.id i,hit⟩)
  intro w v p q eq
  let i := idx u ht w
  let j := idx u ht v
  have l : Presents i.X w := ⟨p,rfl⟩
  have r : Presents j.X v := ⟨q,rfl⟩
  obtain ⟨R,hR,hr⟩ := (S.raw (i:=i) (j:=j) l r).mpr ((test i j w v l r).mp eq)
  exact ⟨R,book.link hR,book.sound hR,hr⟩

def On (M : Model.{u}) (n e L y w : M.obj) :=
  Valid M n w ∧ ans M e L n w = y

def tuples (M : Model.{u}) (n e L y : M.obj) :=
  cut M (M.power (prod M n (M.power (IU323.C M)))) (On M n e L y)

def level (M : Model.{u}) (o : Bool) (n e L y : M.obj) :=
  img M (tuples M n e L y) (repr M o n)

theorem tupleAt : M.mem w (tuples M n e L y) ↔ On M n e L y w := by
  unfold tuples
  rw [mem_cut _ (by unfold On Valid Distinct ans liftTuple; so),M.power_spec]
  exact ⟨And.right,fun h => ⟨graphBound ⟨h.1.1.1,fun i hi =>
    (M.power_spec _ _).mpr (h.1.1.2 i hi).1⟩,h⟩⟩

theorem atLevel (o : Bool) (n e L y : M.obj) :
    Level M o n (level M o n e L y) (On M n e L y) := by
  intro z; unfold level
  rw [mem_img _ (dr o (V.const n) (V.root M))]
  exact exists_congr fun _ => and_congr_left fun _ => tupleAt

theorem stable (c : Classifier M m e L K) (p : On M m.v e L y w) :
    Stable M m.v w (K w) (On M m.v e L y) := by
  intro v q eq r
  exact ⟨q,(c.stay w v p.1.1 q.1 eq r).symm.trans p.2⟩

def Separated (M : Model.{u}) (R : M.obj) := ∀ B, M.atPair R M.empty B → B = M.empty

theorem fixed (c : Classifier M m e L K) (p : On M m.v e L y w) (q : On M m.v e L y v)
    (h : Separated M (K w)) (k : Separated M (K v)) :
    supp M m.v w = supp M m.v v := by
  obtain ⟨R,r,s,t⟩ := c.compare w v p.1.1 q.1.1 (p.2.trans q.2.symm)
  apply M.ext; intro z; rw [occupied,occupied]
  by_cases hz : M.sub z M.omega
  · have u := s _ _ _ _ r.bot (t _ hz)
    exact ⟨fun a g => a (h _ (u.mpr (by rw [g]; exact (c.kernel v).bot))),
      fun a g => a (k _ (u.mp (by rw [g]; exact (c.kernel w).bot)))⟩
  exact iff_of_false
    (fun a => hz ((M.power_spec _ _).mp ((support (nsmall m) p.1.1).1 _ (occupied.mpr a))))
    (fun a => hz ((M.power_spec _ _).mp ((support (nsmall m) q.1.1).1 _ (occupied.mpr a))))

theorem fitRigid (c : Classifier M m e L K) (q : On M m.v e L y v)
    (s : Sound M (K w) (K v) R) (h : Hits M m.v m.v w v R) (r : Rigid M m.v v (K v)) :
    Small M (cut M (tuples M m.v e L y) (fun x => Hits M m.v m.v w x R)) := by
  let E := exc M m.v v (K v)
  apply (((nsmall m).product (excSmall r)).power.image (drebuild m.v v E)).down
  intro x hx
  rw [mem_cut _ (by unfold Hits; so)] at hx
  apply fit q.1.1 (tupleAt.mp hx.1).1.1
  intro z hz off
  by_contra he
  apply off; apply excAt.mpr
  refine ⟨(M.power_spec _ _).mpr hz,_,(s _ _ _ _ (h _ hz) (hx.2 _ hz)).mp ?_,he⟩
  exact (c.kernel w).refl _ ((in_shape _ _).2.2.2 _ hz)

end Fiber323

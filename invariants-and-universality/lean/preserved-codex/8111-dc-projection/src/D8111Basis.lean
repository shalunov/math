import D8111Words

/-! Raw-object charts. A normalization map with image precisely the
actual addresses permits first-order tests for equality of events. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

structure Basis (C : Chart M) where
  norm : M.obj → M.obj
  range : ∀ z, ∃ x, norm z = C.addr x
  fix : ∀ x, norm (C.addr x) = C.addr x
  normD : ∀ {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj},
    V A a → V A (fun t => norm (a t))
  front : M.obj → N M → N M
  frontD : ∀ {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} {i : Γ → N M},
    V A a → Num A i → Num A (fun t => front (a t) (i t))
  near : ∀ x y n, C.near x y n ↔ front (C.addr x) n = front (C.addr y) n

def run (M : Model.{u}) (z : M.obj) : IU8111.Seq M := ⟨val M z,fnVal M z⟩
def playAt (M : Model.{u}) (z : M.obj) : Plays M :=
  (run M (firstObj M z), run M (secondObj M z))
theorem play_fix (p : Plays M) : playAt M ((plays M).addr p) = p := by
  change playAt M (M.ordered (graphOf p.1.val) (graphOf p.2.val)) = _
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [playAt,run,fst_pair,snd_pair,p.1.2.graph.fun_eq,p.2.2.graph.fun_eq]

def pairPrefix (M : Model.{u}) (z : M.obj) (n : N M) :=
  cp (tab n (val M (firstObj M z))) (tab n (val M (secondObj M z)))

theorem cp_iff (r s t u : N M) : cp r s = cp t u ↔ r = t ∧ s = u :=
  ⟨cp_inj,fun ⟨e,g⟩ => by rw [e,g]⟩

def playBasis (M : Model.{u}) : Basis (plays M) where
  norm := fun z => (plays M).addr (playAt M z)
  range := fun z => ⟨_,rfl⟩
  fix := fun p => congrArg (plays M).addr (play_fix p)
  normD := fun h => (FnV.rd (fstD h)).graph.ord (FnV.rd (sndD h)).graph
  front := pairPrefix M
  frontD := fun h d => (d.tab (FnV.rd (fstD h))).cp (d.tab (FnV.rd (sndD h)))
  near := by
    intro p q n
    change Prefix p.1.val q.1.val n ∧ Prefix p.2.val q.2.val n ↔
      pairPrefix M (M.ordered (graphOf p.1.val) (graphOf p.2.val)) n =
      pairPrefix M (M.ordered (graphOf q.1.val) (graphOf q.2.val)) n
    simp only [pairPrefix,fst_pair,snd_pair,p.1.2.graph.fun_eq,p.2.2.graph.fun_eq,
      q.1.2.graph.fun_eq,q.2.2.graph.fun_eq,cp_iff,tab_prefix p.1.2 q.1.2,tab_prefix p.2.2 q.2.2]

def tripleBasis (M : Model.{u}) : Basis (triple M) where
  norm := fun z => M.ordered ((playBasis M).norm (firstObj M z)) (view M (secondObj M z)).v
  range := fun z => ⟨(playAt M (firstObj M z),view M (secondObj M z)),rfl⟩
  fix := by
    intro z
    change M.ordered ((playBasis M).norm (firstObj M (M.ordered ((plays M).addr z.1) z.2.v)))
      (view M (secondObj M (M.ordered ((plays M).addr z.1) z.2.v))).v = _
    rw [fst_pair,snd_pair,view_eq]
    exact congrArg (fun u => M.ordered u z.2.v) ((playBasis M).fix z.1)
  normD := fun h => ((playBasis M).normD (fstD h)).ord (RV.view (sndD h)).v
  front := fun z n => cp ((playBasis M).front (firstObj M z) n) (Cyl (view M (secondObj M z)) n)
  frontD := fun h d => ((playBasis M).frontD (fstD h) d).cp (cylD (RV.view (sndD h)) d)
  near := by
    intro p q n
    change (plays M).near p.1 q.1 n ∧ Agree p.2 q.2 n ↔
      cp ((playBasis M).front (firstObj M (M.ordered ((plays M).addr p.1) p.2.v)) n)
        (Cyl (view M (secondObj M (M.ordered ((plays M).addr p.1) p.2.v))) n) =
      cp ((playBasis M).front (firstObj M (M.ordered ((plays M).addr q.1) q.2.v)) n)
        (Cyl (view M (secondObj M (M.ordered ((plays M).addr q.1) q.2.v))) n)
    simp only [fst_pair,snd_pair,view_eq,cp_iff]
    exact and_congr ((playBasis M).near p.1 q.1 n) (tab_prefix (n:=n) (bitIn p.2) (bitIn q.2)).symm

variable (B : Basis C)
def CylTest (z : M.obj) (k : N M) :=
  k ≠ 0 ∧ B.front z (lo (pred k)) = hi (pred k)
theorem cylTestD (u : V A a) (d : Num A i) :
    D A (fun z => CylTest B (a z) (i z)) :=
  (d.eq (Num.const 0)).neg.and ((B.frontD u d.pred.lo).eq d.pred.hi)
theorem cylinder_open (k : N M) : C.IsOpen (fun t => CylTest B (C.addr t) k) := by
  intro t h
  refine ⟨lo (pred k),fun r e => ⟨h.1,?_⟩⟩
  exact ((B.near _ _ _).mp e).symm.trans h.2
theorem cylinder_basis (t : C.X) (n : N M) :
    ∃ k, ∀ r, CylTest B (C.addr r) k ↔ C.near t r n := by
  refine ⟨S (cp n (B.front (C.addr t) n)),fun r => ?_⟩
  rw [CylTest,pred_s,lo_cp,hi_cp,and_iff_right (sn _),B.near,eq_comm]

end IU8111DC

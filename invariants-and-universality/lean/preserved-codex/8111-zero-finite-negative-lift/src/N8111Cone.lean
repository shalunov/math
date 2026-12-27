import N8111Lift

/-! The two internal graphs have exactly the legal histories extending the selected witness as domain. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def cone (T : Tree M) (b : M.obj) := Chart.part M T.nodes (Below T b)

theorem mem_cone (T : Tree M) (b h : M.obj) :
    M.mem h (cone T b) ↔ M.mem h T.nodes ∧ Below T b h :=
  Chart.part_spec (belowD T (V.const b) (V.root M)) h

def indices (T : Tree M) (P : M.obj) (k : N M) (b : M.obj) :=
  draw M (cone T b) (fun h => (first T P k h).v)

def lifts (T : Tree M) (k : N M) (w b : M.obj) :=
  draw M (cone T b) (word T k w b)

theorem index_exact (T : Tree M) (P : M.obj) (k : N M) (b : M.obj) :
    Exact M (cone T b) (fun h => (first T P k h).v) (indices T P k b) :=
  draw_spec _ (firstD T P k (V.root M)).v

theorem lifts_exact (T : Tree M) (k : N M) (w b : M.obj) :
    Exact M (cone T b) (word T k w b) (lifts T k w b) :=
  draw_spec _ (wordD T k w b (V.root M))

theorem cone_up (v : M.mem g (cone T b)) (u : M.mem h T.nodes) (l : Below T g h) :
    M.mem h (cone T b) :=
  (mem_cone _ _ _).mpr ⟨u,((mem_cone _ _ _).mp v).2.transitive l u⟩

theorem cone_cut (v : M.mem h (cone T b)) (d : depth T b ≤ n) (e : n ≤ depth T h) :
    M.mem (cut h n) (cone T b) := by
  obtain ⟨u,l⟩ := (mem_cone _ _ _).mp v
  exact (mem_cone _ _ _).mpr ⟨T.closed h u _ e,common l (initial u e) u
    (by rw [dcut u e]; exact d)⟩

theorem Origin.index_get (o : Origin c k s z a Q w f m b) (v : M.mem h (cone T b)) :
    read M (indices T P k b) h = m.v := by
  obtain ⟨u,l⟩ := (mem_cone _ _ _).mp v
  rw [(index_exact _ _ _ _).get v,(o.found.stable u l).1]

theorem Origin.lookup (o : Origin c k s z a Q w f m b) (v : M.mem h (cone T b)) :
    Lifted c k s z a Q w f m b h (read M (lifts T k w b) h) := by
  obtain ⟨u,l⟩ := (mem_cone _ _ _).mp v
  rw [(lifts_exact _ _ _ _).get v]
  exact o.lifted u l

theorem Origin.coherent (o : Origin c k s z a Q w f m b)
    (v : M.mem g (cone T b)) (u : M.mem h T.nodes) (l : Below T g h) :
    cut (read M (lifts T k w b) h) (depth T g) = read M (lifts T k w b) g := by
  obtain ⟨r,d⟩ := (mem_cone _ _ _).mp v
  rw [(lifts_exact _ _ _ _).get (cone_up v u l),(lifts_exact _ _ _ _).get v]
  exact o.truncate r d l u

theorem Origin.two_cuts (o : Origin c k s z a Q w f m b)
    (v : M.mem h (cone T b)) (d : m ≤ n) (e : n ≤ l) (r : l ≤ depth T h) :
    cut (read M (lifts T k w b) (cut h l)) n = read M (lifts T k w b) (cut h n) := by
  have u := ((mem_cone _ _ _).mp v).1
  have j := cone_cut v (n:=n) (by rw [o.found.length]; exact d) (ll e r)
  have t := o.coherent j (T.closed _ u _ r) (ordered_cuts u e r)
  rwa [dcut u (ll e r)] at t

end IU8111DC.TreeGame.Challenge.Negative

import IU1643DCompiler

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P} {X Y : Type}

abbrev Part (M : Set V) (i : X ↪ V) := {x : X // i x ∈ M}
def axis (M : Set V) (i : X ↪ V) := πM M (ZFSet.range i)
def node (M : Set V) (i : X ↪ V) (x : X) := πM M (i x)

def tensor (i : X ↪ V) (j : Y ↪ V) : (X × Y) ↪ V :=
  ⟨fun z => ZFSet.pair (i z.1) (j z.2),by
    intro u v h
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp h
    exact Prod.ext (i.injective a) (j.injective b)⟩

def spanV (i : X ↪ V) (j : Y ↪ V) := (ZFSet.range i).prod (ZFSet.range j)

theorem node_axis {i : X ↪ V} {x : X} (hx : i x ∈ M) : node M i x ∈ axis M i :=
  (mem_π ..).mpr ⟨i x,hx,ZFSet.mem_range_self _,rfl⟩

theorem lift_axis {i : X ↪ V} {u : V} (hu : u ∈ axis M i) :
    ∃ x : X, i x ∈ M ∧ node M i x = u := by
  obtain ⟨z,hz,k,e⟩ := (mem_π ..).mp hu
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp k
  exact ⟨x,hz,e⟩

theorem span_mem (i : X ↪ V) (j : Y ↪ V) (x : X) (y : Y) :
    ZFSet.pair (i x) (j y) ∈ spanV i j :=
  ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self _,ZFSet.mem_range_self _⟩

theorem app_closed (g : Ground D M G) {x f : V} (hf : f ∈ M) (hx : x ∈ M) :
    valAt f x ∈ M := g.elementary.terms [f,x] (by simp [elem,hf,hx]) (.app (.v 0) (.v 1))

theorem lookup_closed (g : Ground D M G) {T : Type*} [Small.{0} T]
    {i : T ↪ V} {f : T → V} {t : T} (h : graph i f ∈ M) (ht : i t ∈ M) : f t ∈ M := by
  rw [← read_graph i.injective f t]
  exact app_closed g h ht

theorem intersection (g : Ground D M G) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    x ∩ y ∈ M := by
  let φ := F.all (iffF (.mem (.v 0) (.v 1)) (both (.mem (.v 0) (.v 2)) (.mem (.v 0) (.v 3))))
  have meaning (z : V) : sat (envOf [z,x,y]) φ ↔ z = x ∩ y := by
    simp only [φ,sat,sat_iff,sat_both,ev,envOf,push]
    exact ⟨fun h => ZFSet.ext fun w => (h w).trans ZFSet.mem_inter.symm,
      fun e => e.symm ▸ fun _ => ZFSet.mem_inter⟩
  have sub : elem M [x,y] := by simp [elem,hx,hy]
  have e : sat (envOf [x,y]) (ex φ) := (sat_ex ..).mpr ⟨x ∩ y,(meaning _).mpr rfl⟩
  have witness := (g.elementary.truth _ sub _).mpr e
  by_contra no
  apply witness
  intro z hz h
  have eq := (meaning z).mp ((g.elementary.truth _ (show elem M [z,x,y] by
    simp [elem,hz,hx,hy]) _).mp h)
  exact no (eq ▸ hz)

theorem old_witness (g : Ground D M G) {R u : V} {p : P}
    (hR : R ∈ M) (hu : u ∈ M) (hp : p ∈ G) (w : On D R u p) : Holds G R u := by
  let φ := both (.mem (.v 0) (.v 1))
    (both (.mem (opair (.v 2) (.v 0)) (.v 3)) (.mem (opair (.v 4) (.v 0)) (.v 5)))
  let l := [codes Set.univ,encode P p,orderCode D,u,R]
  have hpe : encode P p ∈ M := g.generic.sub hp
  have sub : elem M l := by simp [elem,l,g.conditions,hpe,g.relation,hu,hR]
  have meaning (z : V) : sat (envOf (z::l)) φ ↔ z ∈ codes Set.univ ∧
      ZFSet.pair (encode P p) z ∈ orderCode D ∧ ZFSet.pair u z ∈ R := by
    simp only [φ,sat_both,sat,ev,envOf,push,l,opair]
    exact Iff.rfl
  obtain ⟨q,a,b⟩ := w
  have yes : sat (envOf l) (ex φ) := (sat_ex ..).mpr ⟨encode P q,
    (meaning _).mpr ⟨(mem_codes ..).mpr (Set.mem_univ _),(mem_order ..).mpr a,b⟩⟩
  have wit := (g.elementary.truth _ sub _).mpr yes
  by_contra no
  apply wit
  intro z hz v
  have cl : elem M (z::l) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hz
    · exact sub _ hy
  obtain ⟨m,e,h⟩ := (meaning z).mp ((g.elementary.truth _ cl _).mp v)
  obtain ⟨r,rfl⟩ := ZFSet.mem_range.mp m
  exact no ⟨_,g.generic.weaker _ hp r.val hz ((mem_order ..).mp e),h⟩

end
end InvariantsUniversality.FixedMoving.Decoder

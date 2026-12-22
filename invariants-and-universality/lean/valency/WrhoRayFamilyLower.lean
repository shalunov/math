module

public import DecoratedRayLower
public import CountableComponentRepair
public import GraphCode
public import SmallCoverMenus

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root

/-- A literal Wρ exceptional component, represented by its vertex set.
Both degree comparisons use the whole graph, not the low-degree subgraph. -/
def WrhoExceptionalComponents {V : Type u} (G : SimpleGraph V) : Set (Set V) :=
  {C | (∃ x, valency G x ≤ ℵ₀ ∧
      C = {y | (IU.ValencyUpper.countableDegreeGraph G).Reachable x y}) ∧
    {y | y ∈ C ∧ valency G y < ℵ₀}.Infinite}

abbrev WrhoGraph (κ ρ : Cardinal.{u}) :=
  {G : GraphCode κ // (∀ x, valency G.graph x < κ) ∧
    Cardinal.mk (WrhoExceptionalComponents G.graph) ≤ ρ}

-- Local summand adapter.  The paired-root build exports an equivalent
-- operation but at a disjoint prefixed copy of RootDecoder.
def familySigma {I : Type u} {V : I → Type u} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj a b := ∃ e : a.1 = b.1, (G b.1).Adj (congrArg V e ▸ a.2) b.2
  symm.symm := by
    rintro ⟨a,v⟩ ⟨b,w⟩ ⟨h,hw⟩
    change a = b at h
    subst b
    exact ⟨rfl,hw.symm⟩
  loopless.irrefl := by
    rintro ⟨a,v⟩ ⟨_,h⟩
    exact h.ne rfl

def familySigmaIn {I : Type u} {V : I → Type u} (G : ∀ i, SimpleGraph (V i))
    (i : I) : G i ↪g familySigma G where
  toFun := Sigma.mk i
  inj' := by intro x y h; cases h; rfl
  map_rel_iff' := by
    intro x y
    change (∃ e : i = i, (G i).Adj (congrArg V e ▸ x) y) ↔ (G i).Adj x y
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨rfl,h⟩⟩

theorem familySigmaIn_valency {I : Type u} {V : I → Type u}
    (G : ∀ i, SimpleGraph (V i)) (i : I) :
    PreservesValency (G i) (familySigma G) (familySigmaIn G i) := by
  intro x
  apply Cardinal.mk_congr
  apply Equiv.ofBijective (fun y : (G i).neighborSet x =>
    (⟨Sigma.mk i y.1,(familySigmaIn G i).toHom.map_adj y.2⟩ :
      (familySigma G).neighborSet (Sigma.mk i x)))
  constructor
  · intro a b h
    exact Subtype.ext ((familySigmaIn G i).injective (congrArg Subtype.val h))
  · rintro ⟨⟨j,y⟩,h⟩
    obtain ⟨hi,ha⟩ := h
    change i = j at hi
    subst j
    exact ⟨⟨y,ha⟩,rfl⟩

abbrev BinaryRayCode : Type u := ULift.{u} (ℕ → Bool)

theorem mk_binaryRayCode : Cardinal.mk BinaryRayCode.{u} = (2 : Cardinal.{u}) ^ ℵ₀ := by
  simp [Cardinal.mk_uLift, Cardinal.lift_power]

theorem mk_rayVertex_le (s : ℕ → Bool) :
    Cardinal.mk (RayVertex.{u} s) ≤ ℵ₀ := by
  let e : RayVertex.{u} s → ULift.{u} (ℕ × ℕ)
    | .spine n => ⟨(n,0)⟩
    | .leaf n k => ⟨(n,k.val+1)⟩
  have he : Function.Injective e := by
    intro x y h
    have h1 := congrArg (fun z : ULift.{u} (ℕ × ℕ) => z.down.1) h
    have h2 := congrArg (fun z : ULift.{u} (ℕ × ℕ) => z.down.2) h
    cases x with
    | spine n =>
      cases y with
      | spine m => exact congrArg RayVertex.spine h1
      | leaf m k =>
        change 0 = k.val+1 at h2
        omega
    | leaf n k =>
      cases y with
      | spine m =>
        change k.val+1 = 0 at h2
        omega
      | leaf m l =>
        change n = m at h1
        subst m
        change k.val+1 = l.val+1 at h2
        have hkl : k = l := Fin.ext (Nat.add_right_cancel h2)
        subst l
        rfl
  exact (Cardinal.mk_le_of_injective he).trans_eq (by simp)

/-- A component-disjoint ray for each requested code, with its genuine graph. -/
abbrev RayFamilyVertices (S : Set BinaryRayCode.{u}) :=
  Σ i : S, RayVertex.{u} i.val.down

def rayFamily (S : Set BinaryRayCode.{u}) : SimpleGraph (RayFamilyVertices S) :=
  familySigma (fun i => DecoratedRay i.val.down)

theorem mk_rayFamily_le {S : Set BinaryRayCode.{u}} {κ : Cardinal.{u}}
    (hω : ℵ₀ ≤ κ) (hS : Cardinal.mk S ≤ κ) :
    Cardinal.mk (RayFamilyVertices S) ≤ κ := by
  calc
    _ = Cardinal.sum (fun i : S => Cardinal.mk (RayVertex.{u} i.val.down)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : S => κ) :=
      Cardinal.sum_le_sum _ _ (fun i => (mk_rayVertex_le i.val.down).trans hω)
    _ = Cardinal.mk S * κ := Cardinal.sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hS le_rfl
    _ = κ := Cardinal.mul_eq_self hω

theorem rayFamily_finite {S : Set BinaryRayCode.{u}} (x : RayFamilyVertices S) :
    valency (rayFamily S) x < ℵ₀ := by
  obtain ⟨i,v⟩ := x
  exact ((familySigmaIn_valency (fun j : S => DecoratedRay j.val.down) i v).symm.trans_lt
    (Cardinal.mk_lt_aleph0_iff.mpr (ray_finite_neighborSet v)))

theorem lowGraph_eq_when_locally_finite {V : Type u} (G : SimpleGraph V)
    (h : ∀ x, valency G x < ℵ₀) : IU.ValencyUpper.countableDegreeGraph G = G := by
  ext x y
  exact ⟨And.left, fun hxy => ⟨hxy,(h x).le,(h y).le⟩⟩

variable {S : Set BinaryRayCode.{u}} {κ : Cardinal.{u}}
variable (hcard : Cardinal.mk (RayFamilyVertices S) ≤ κ)

/-- Put the actual ray union on the same fixed cardinal carrier used by other covers. -/
noncomputable def rayFamilyCode : GraphCode κ := GraphCode.ofGraph (rayFamily S) hcard

noncomputable def rayFamilyIso : rayFamily S ≃g (rayFamilyCode hcard).graph :=
  GraphCode.normalIso _ hcard

noncomputable def rayFamilyIn (i : S) :
    DecoratedRay.{u} i.val.down ↪g (rayFamilyCode hcard).graph :=
  (rayFamilyIso hcard).toEmbedding.comp
    (familySigmaIn (fun j : S => DecoratedRay j.val.down) i)

theorem rayFamilyIn_valency (i : S) :
    PreservesValency (DecoratedRay.{u} i.val.down) (rayFamilyCode hcard).graph
      (rayFamilyIn hcard i) :=
  fun v => (familySigmaIn_valency (fun j : S => DecoratedRay j.val.down) i v).trans
    (valency_iso (rayFamilyIso hcard) (Sigma.mk i v))

theorem rayFamilyCode_finite (x : (rayFamilyCode hcard).verts) :
    valency (rayFamilyCode hcard).graph x < ℵ₀ := by
  rw [valency_iso (rayFamilyIso hcard).symm]
  exact rayFamily_finite ((rayFamilyIso hcard).symm x)

theorem rayFamilyIn_component (i : S) (x : RayVertex.{u} i.val.down) :
    Set.range (rayFamilyIn hcard i) =
      {y | (rayFamilyCode hcard).graph.Reachable (rayFamilyIn hcard i x) y} := by
  let f := rayFamilyIn hcard i
  have h := ray_image_eq_host_component (rayFamilyCode hcard).graph f.toHom
    f.injective (rayFamilyIn_valency hcard i)
  change Set.range f.toHom = {y | (rayFamilyCode hcard).graph.Reachable (f.toHom x) y}
  rw [h]
  have hx := (ray_root_reaches x).map f.toHom
  ext y
  exact ⟨hx.symm.trans, hx.trans⟩

/-- Every request code gives exactly one exceptional component, and there are no others. -/
theorem mk_wrhoExceptional_rayFamily :
    Cardinal.mk (WrhoExceptionalComponents (rayFamilyCode hcard).graph) = Cardinal.mk S := by
  let H := (rayFamilyCode hcard).graph
  have hF := rayFamilyCode_finite hcard
  have hLow : IU.ValencyUpper.countableDegreeGraph H = H :=
    lowGraph_eq_when_locally_finite H hF
  let a (i : S) : Set (rayFamilyCode hcard).verts := Set.range (rayFamilyIn hcard i)
  have ha (i : S) : a i ∈ WrhoExceptionalComponents H := by
    constructor
    · refine ⟨rayFamilyIn hcard i (.spine 0), (hF _).le, ?_⟩
      rw [hLow]
      exact rayFamilyIn_component hcard i (.spine 0)
    · have hi : Function.Injective
          (fun n : ℕ => rayFamilyIn hcard i (.spine n)) :=
        fun _ _ h => RayVertex.spine.inj ((rayFamilyIn hcard i).injective h)
      exact (Set.infinite_range_of_injective hi).mono (by
        rintro _ ⟨n,rfl⟩
        exact ⟨⟨.spine n,rfl⟩, hF _⟩)
  let f (i : S) : WrhoExceptionalComponents H := ⟨a i, ha i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hset : a i = a j := congrArg Subtype.val hij
    have hx : rayFamilyIn hcard i (.spine 0) ∈ a j :=
      hset ▸ (show rayFamilyIn hcard i (.spine 0) ∈ a i from ⟨.spine 0,rfl⟩)
    obtain ⟨z,hz⟩ := hx
    have hsame : (⟨j,z⟩ : RayFamilyVertices S) = ⟨i,.spine 0⟩ :=
      (rayFamilyIso hcard).injective hz
    exact (congrArg Sigma.fst hsame).symm
  have hs : Function.Surjective f := by
    rintro ⟨C,⟨x,_,hx⟩,_⟩
    have raw : ∃ i v, x = rayFamilyIn hcard i v := by
      obtain ⟨⟨i,v⟩,he⟩ := (rayFamilyIso hcard).surjective x
      exact ⟨i,v,he.symm⟩
    obtain ⟨i,v,rfl⟩ := raw
    refine ⟨i,Subtype.ext ?_⟩
    rw [hLow] at hx
    exact (rayFamilyIn_component hcard i v).trans hx.symm
  exact (Cardinal.mk_congr (Equiv.ofBijective f ⟨hf,hs⟩)).symm

noncomputable def wrhoRayGuest (hω : ℵ₀ ≤ κ) {ρ : Cardinal.{u}}
    (hρ : ρ ≤ κ) (S : SmallSubset BinaryRayCode.{u} ρ) : WrhoGraph κ ρ :=
  let hc := mk_rayFamily_le hω (S.property.trans hρ)
  ⟨rayFamilyCode hc, fun x => (rayFamilyCode_finite hc x).trans_le hω,
    (mk_wrhoExceptional_rayFamily hc).trans_le S.property⟩

/-- Even for weak adjacency-preserving, injective exact-valency maps the hosts
must give an E_aleph-zero(ρ,κ)-sized family. No host degree cap, singularity,
or cardinal arithmetic is needed for this lower bound. -/
theorem wrho_graph_cover_implies_E {κ ρ q : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (hρ : ρ ≤ κ)
    (h : CofinalAt (fun (G : WrhoGraph κ ρ) (H : GraphCode κ) =>
      ∃ f : G.val.graph →g H.graph, Function.Injective f ∧
        PreservesValency G.val.graph H.graph f) q) :
    GlobalSubsetCover BinaryRayCode.{u} ρ κ q := by
  apply cofinalAt_of_coding (wrhoRayGuest hω hρ)
    (fun H : GraphCode κ => ⟨RealizedRayCodes H.graph,
      (mk_realizedRayCodes_le H.graph).trans
        ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out κ))⟩) _ q h
  intro S H hcover s hs
  obtain ⟨f, hfi, hfv⟩ := hcover
  let i : S.val := ⟨s,hs⟩
  let hi := mk_rayFamily_le hω (S.property.trans hρ)
  let e := rayFamilyIn hi i
  exact ⟨f.comp e.toHom, hfi.comp e.injective, fun x =>
    (rayFamilyIn_valency hi i x).trans (hfv (e x))⟩

/-- In particular this covers the book's induced version; an isometric
cover is also induced and can forget the distance equality. -/
theorem wrho_induced_cover_implies_E {κ ρ q : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (hρ : ρ ≤ κ)
    (h : CofinalAt (fun (G : WrhoGraph κ ρ) (H : GraphCode κ) =>
      ∃ f : G.val.graph ↪g H.graph, PreservesValency G.val.graph H.graph f) q) :
    GlobalSubsetCover BinaryRayCode.{u} ρ κ q := by
  apply wrho_graph_cover_implies_E hω hρ
  obtain ⟨F,hF,hcov⟩ := h
  refine ⟨F,hF,fun G => ?_⟩
  obtain ⟨H,hH,f,hvf⟩ := hcov G
  exact ⟨H,hH,f.toHom,f.injective,hvf⟩

#print axioms mk_binaryRayCode
#print axioms mk_wrhoExceptional_rayFamily
#print axioms wrho_graph_cover_implies_E
#print axioms wrho_induced_cover_implies_E

end IU.Root

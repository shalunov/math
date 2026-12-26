import WeightSize16410

/-! The genuine internal symmetric invariant triple-shrinking step in
Birkhoff--Kakutani metrization of a SIN group. All sets and product and
inversion tests live in the original first-order model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}} (G : GroupCode M)

theorem product_mem {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    M.mem (G.prod x y) G.carrier := by
  obtain ⟨P,prod,h⟩ := G.binary
  exact (h.2 _ ((prod _).mpr ⟨x,y,hx,hy,rfl⟩)).1

theorem inverse_mem {x : M.obj} (hx : M.mem x G.carrier) : M.mem (G.inverse x) G.carrier :=
  (G.unary.2 _ hx).1

private theorem assoc {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem z G.carrier) :
    G.prod (G.prod x y) z = G.prod x (G.prod y z) := G.assoc _ _ _ hx hy hz

private theorem unitL {x : M.obj} (hx : M.mem x G.carrier) : G.prod G.id x = x := (G.unit_law x hx).1
private theorem unitR {x : M.obj} (hx : M.mem x G.carrier) : G.prod x G.id = x := (G.unit_law x hx).2
private theorem invL {x : M.obj} (hx : M.mem x G.carrier) : G.prod (G.inverse x) x = G.id := (G.inv_law x hx).1
private theorem invR {x : M.obj} (hx : M.mem x G.carrier) : G.prod x (G.inverse x) = G.id := (G.inv_law x hx).2

private theorem inv_unique {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (h : G.prod y x = G.id) : y = G.inverse x := by
  calc
    y = G.prod y G.id := (unitR G hy).symm
    _ = G.prod y (G.prod x (G.inverse x)) := congrArg (G.prod y) (invR G hx).symm
    _ = G.prod (G.prod y x) (G.inverse x) := (assoc G hy hx (inverse_mem G hx)).symm
    _ = G.prod G.id (G.inverse x) := congrArg (fun t => G.prod t (G.inverse x)) h
    _ = G.inverse x := unitL G (inverse_mem G hx)

theorem inverse_identity : G.inverse G.id = G.id :=
  (inv_unique G G.unit_mem G.unit_mem (unitL G G.unit_mem)).symm

theorem inverse_inverse {x : M.obj} (hx : M.mem x G.carrier) :
    G.inverse (G.inverse x) = x :=
  (inv_unique G (inverse_mem G hx) hx (invR G hx)).symm

theorem inverse_product {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.inverse (G.prod x y) = G.prod (G.inverse y) (G.inverse x) := by
  have ix := inverse_mem G hx
  have iy := inverse_mem G hy
  symm
  apply inv_unique G (product_mem G hx hy) (product_mem G iy ix)
  calc
    G.prod (G.prod (G.inverse y) (G.inverse x)) (G.prod x y) =
        G.prod (G.inverse y) (G.prod (G.inverse x) (G.prod x y)) :=
          assoc G iy ix (product_mem G hx hy)
    _ = G.prod (G.inverse y) (G.prod (G.prod (G.inverse x) x) y) :=
          congrArg (G.prod (G.inverse y)) (assoc G ix hx hy).symm
    _ = G.prod (G.inverse y) (G.prod G.id y) :=
          congrArg (fun t => G.prod (G.inverse y) (G.prod t y)) (invL G hx)
    _ = G.prod (G.inverse y) y := congrArg (G.prod (G.inverse y)) (unitL G hy)
    _ = G.id := invL G hy

def conjugate (G : GroupCode M) (a x : M.obj) := G.prod (G.prod a x) (G.inverse a)

private theorem inverse_conjugate {a x : M.obj}
    (ha : M.mem a G.carrier) (hx : M.mem x G.carrier) :
    G.inverse (conjugate G a x) = conjugate G a (G.inverse x) := by
  unfold conjugate
  rw [inverse_product G (product_mem G ha hx) (inverse_mem G ha),inverse_inverse G ha,
    inverse_product G ha hx]
  exact (assoc G ha (inverse_mem G hx) (inverse_mem G ha)).symm

def Neighborhood (G : GroupCode M) (t U : M.obj) : Prop :=
  M.mem U t ∧ M.mem G.id U

def Symmetric (G : GroupCode M) (U : M.obj) : Prop :=
  ∀ x, M.mem x U → M.mem (G.inverse x) U

def Normal (G : GroupCode M) (U : M.obj) : Prop :=
  ∀ a x, M.mem a G.carrier → M.mem x U → M.mem (conjugate G a x) U

def CubeInto (G : GroupCode M) (U V : M.obj) : Prop :=
  ∀ x y z, M.mem x U → M.mem y U → M.mem z U → M.mem (G.prod (G.prod x y) z) V

private theorem open_from_local {t U : M.obj} (top : GroupTopology G t)
    (localBasis : ∀ x, M.mem x U → ∃ V, M.mem V t ∧ M.mem x V ∧ M.sub V U) :
    M.mem U t := by
  obtain ⟨W,code⟩ := M.cut t (M.env U) (fun s => M.sub (s 0) (s 1)) (D.sub M 0 1)
  have read (V) : M.mem V W ↔ M.mem V t ∧ M.sub V U := code V
  have e : M.sUnion W = U := M.laws.ext _ _ fun x =>
    (M.laws.union_spec _ _).trans ⟨fun ⟨V,VW,xV⟩ => ((read _).mp VW).2 x xV,
      fun xU => by
        obtain ⟨V,Vt,xV,sub⟩ := localBasis x xU
        exact ⟨V,(read V).mpr ⟨Vt,sub⟩,xV⟩⟩
  exact e ▸ top.unions W (fun V VW => ((read V).mp VW).1)

private theorem open_inverse_preimage {t U : M.obj} (top : GroupTopology G t) (Ut : M.mem U t) :
    ∃ W, M.mem W t ∧ ∀ x, M.mem x W ↔ M.mem x G.carrier ∧ M.mem (G.inverse x) U := by
  obtain ⟨W,code⟩ := M.cut G.carrier (push G.inv (M.env U))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.mem y (s 2)) (by int16410)
  have read (x) : M.mem x W ↔ M.mem x G.carrier ∧ M.mem (G.inverse x) U := by
    refine (code x).trans (and_congr_right fun hx => ?_)
    refine ⟨?_,fun h => ⟨_,(G.unary.2 x hx).2,h⟩⟩
    rintro ⟨y,p,h⟩
    have e : G.inverse x = y := map_at G.unary p
    exact e.symm ▸ h
  refine ⟨W,open_from_local G top ?_,read⟩
  intro x xW
  obtain ⟨hx,xi⟩ := (read x).mp xW
  obtain ⟨V,Vt,xV,h⟩ := top.inv x hx U Ut xi
  exact ⟨V,Vt,xV,fun y yV => (read y).mpr ⟨top.subsets V Vt y yV,h y yV⟩⟩

private theorem open_inter {t U V : M.obj} (top : GroupTopology G t)
    (Ut : M.mem U t) (Vt : M.mem V t) :
    ∃ W, M.mem W t ∧ ∀ x, M.mem x W ↔ M.mem x U ∧ M.mem x V := by
  obtain ⟨W,hW⟩ := M.cut U (M.env V) (fun s => M.mem (s 0) (s 1)) (D.atom M 0 1)
  exact ⟨W,top.inter U V W Ut Vt hW,hW⟩

theorem symmetric_normal_refinement {t U : M.obj} (hs : MetrizableSIN G t)
    (hU : Neighborhood G t U) :
    ∃ W, Neighborhood G t W ∧ M.sub W U ∧ Symmetric G W ∧ Normal G W := by
  obtain ⟨V,Vt,ev,sub,normal⟩ := hs.sin U hU.1 hU.2
  obtain ⟨W,Wt,pre⟩ := open_inverse_preimage G hs.toGroupTopology Vt
  obtain ⟨B,Bt,hB⟩ := open_inter G hs.toGroupTopology Vt Wt
  refine ⟨B,⟨Bt,(hB _).mpr ⟨ev,(pre _).mpr ⟨G.unit_mem,(inverse_identity G).symm ▸ ev⟩⟩⟩,
    fun x h => sub _ ((hB x).mp h).1,?_ ,?_⟩
  · intro x hx
    obtain ⟨xV,xW⟩ := (hB x).mp hx
    obtain ⟨xc,iv⟩ := (pre x).mp xW
    exact (hB _).mpr ⟨iv,(pre _).mpr ⟨inverse_mem G xc,(inverse_inverse G xc).symm ▸ xV⟩⟩
  · intro g x hg hx
    obtain ⟨xV,xW⟩ := (hB x).mp hx
    obtain ⟨xc,iv⟩ := (pre x).mp xW
    have zV : M.mem (conjugate G g x) V := normal g x hg xV
    have zc : M.mem (conjugate G g x) G.carrier := hs.subsets V Vt _ zV
    have zi : M.mem (G.inverse (conjugate G g x)) V :=
      (inverse_conjugate G hg xc).symm ▸ normal g (G.inverse x) hg iv
    exact (hB _).mpr ⟨zV,(pre _).mpr ⟨zc,zi⟩⟩

private theorem square_refinement {t U : M.obj} (top : GroupTopology G t)
    (U0 : Neighborhood G t U) :
    ∃ W, Neighborhood G t W ∧ M.sub W U ∧
      ∀ x y, M.mem x W → M.mem y W → M.mem (G.prod x y) U := by
  have mult : M.mem (G.prod G.id G.id) U := (unitL G G.unit_mem).symm ▸ U0.2
  obtain ⟨V,W,Vt,Wt,eV,eW,mul⟩ := top.mul G.id G.id G.unit_mem G.unit_mem U U0.1 mult
  obtain ⟨B,Bt,sect⟩ := open_inter G top Vt Wt
  refine ⟨B,⟨Bt,(sect _).mpr ⟨eV,eW⟩⟩,?_ ,?_⟩
  · intro x hx
    have xC := top.subsets B Bt x hx
    exact (unitR G xC) ▸ mul x G.id ((sect x).mp hx).1 eW
  · intro x y hx hy
    exact mul x y ((sect x).mp hx).1 ((sect y).mp hy).2

/-- Every actual identity neighborhood has a smaller symmetric,
conjugation-invariant open neighborhood whose triple product fits in it. -/
theorem normal_symmetric_cube_refinement {t U : M.obj} (hs : MetrizableSIN G t)
    (hU : Neighborhood G t U) :
    ∃ W, Neighborhood G t W ∧ M.sub W U ∧ Symmetric G W ∧ Normal G W ∧ CubeInto G W U := by
  obtain ⟨B,hB,bU,sqB⟩ := square_refinement G hs.toGroupTopology hU
  obtain ⟨C,hC,cB,sqC⟩ := square_refinement G hs.toGroupTopology hB
  obtain ⟨W,hW,wC,s,n⟩ := symmetric_normal_refinement G hs hC
  exact ⟨W,hW,fun x h => bU _ (cB _ (wC _ h)),s,n,fun x y z hx hy hz =>
    sqB _ _ (sqC x y (wC x hx) (wC y hy)) (cB z (wC z hz))⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.symmetric_normal_refinement
#print axioms IU16410.SINMetric.normal_symmetric_cube_refinement

import SINCubeBasis16410

/-! The whole coded dyadic entourage basis on the original model carrier.
This supplies the difference identity and the topological comparison
needed by the chain-length construction, without giving a pseudometric
to the undistorted dyadic gauges. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}} (G : GroupCode M)

def difference (x y : M.obj) : M.obj := G.prod (G.inverse x) y

private theorem a_mem {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    M.mem (difference G x y) G.carrier := product_mem G (inverse_mem G hx) hy

private theorem a_assoc {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hz : M.mem z G.carrier) :
    G.prod (G.prod x y) z = G.prod x (G.prod y z) := G.assoc _ _ _ hx hy hz

private theorem unitL {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod G.id x = x := (G.unit_law x hx).1
private theorem unitR {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod x G.id = x := (G.unit_law x hx).2
private theorem invL {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod (G.inverse x) x = G.id := (G.inv_law x hx).1
private theorem invR {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod x (G.inverse x) = G.id := (G.inv_law x hx).2

private theorem a_cancel {x a y : M.obj} (hx : M.mem x G.carrier)
    (ha : M.mem a G.carrier) (hy : M.mem y G.carrier) :
    G.prod (G.prod x (G.inverse a)) (G.prod a y) = G.prod x y := by
  have ia := inverse_mem G ha
  rw [a_assoc G hx ia (product_mem G ha hy),← a_assoc G ia ha hy,
    invL G ha,unitL G hy]

private theorem a_right_cancel {x a : M.obj} (hx : M.mem x G.carrier) (ha : M.mem a G.carrier) :
    G.prod (G.prod x a) (G.inverse a) = x := by
  rw [a_assoc G hx ha (inverse_mem G ha),invR G ha,unitR G hx]

private theorem a_restore {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.prod x (difference G x y) = y := by
  unfold difference
  rw [← a_assoc G hx (inverse_mem G hx) hy,invR G hx,unitL G hy]

theorem difference_chain {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hz : M.mem z G.carrier) :
    G.prod (difference G x y) (difference G y z) = difference G x z := by
  unfold difference
  have ix := inverse_mem G hx
  have iy := inverse_mem G hy
  rw [a_assoc G ix hy (product_mem G iy hz),← a_assoc G hy iy hz,
    invR G hy,unitL G hz]

theorem difference_inverse {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.inverse (difference G x y) = difference G y x := by
  unfold difference
  rw [inverse_product G (inverse_mem G hx) hy,inverse_inverse G hx]

theorem difference_left {a x y : M.obj} (ha : M.mem a G.carrier) (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) : difference G (G.prod a x) (G.prod a y) = difference G x y := by
  unfold difference
  rw [inverse_product G ha hx,a_cancel G (inverse_mem G hx) ha hy]

theorem difference_right {a x y : M.obj} (ha : M.mem a G.carrier) (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) :
    difference G (G.prod x a) (G.prod y a) = conjugate G (G.inverse a) (difference G x y) := by
  unfold difference conjugate
  have ia := inverse_mem G ha
  have ix := inverse_mem G hx
  rw [inverse_product G hx ha,inverse_inverse G ha,a_assoc G ia ix (product_mem G hy ha),
    ← a_assoc G ix hy ha,← a_assoc G ia (product_mem G ix hy) ha]

private def RawDifference (M : ZFCModel.{0}) (mul inv x y z : M.obj) : Prop :=
  ∃ ix w, M.atPair inv x ix ∧ w = M.ordered ix y ∧ M.atPair mul w z

private theorem dRawDifference (M : ZFCModel.{0}) (mul inv x y z : Nat) :
    M.D (fun s => RawDifference M (s mul) (s inv) (s x) (s y) (s z)) := by
  unfold RawDifference
  sets16410

private theorem raw_difference_iff {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    RawDifference M G.mul G.inv x y z ↔ difference G x y = z := by
  obtain ⟨P,hP,hMap⟩ := G.binary
  constructor
  · rintro ⟨ix,_,p,rfl,q⟩
    exact (congrArg (fun a => G.prod a y) (map_at G.unary p)).trans (map_at hMap q)
  · rintro rfl
    exact ⟨_,_,(G.unary.2 x hx).2,rfl,
      (hMap.2 _ ((hP _).mpr ⟨_,_,inverse_mem G hx,hy,rfl⟩)).2⟩

/-- Entire one-object graph: the row at n is the actual relation
x⁻¹y ∈ W_n on the whole carrier. -/
def Entourage (M : ZFCModel.{0}) (E n x y : M.obj) : Prop :=
  M.atPair E n (M.ordered x y)

theorem coded_entourage_basis {t f : M.obj} (B : NormalCubeBasis G t f) :
    ∃ E, ∀ n x y, Entourage M E n x y ↔
      M.mem n M.omega ∧ M.mem x G.carrier ∧ M.mem y G.carrier ∧
        M.mem (difference G x y) (M.app f n) := by
  obtain ⟨P,hP⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨E,hE⟩ := M.relate M.omega P (push f (push G.mul (M.env G.inv)))
    (fun s => ∃ x y z U, s 1 = M.ordered x y ∧
      M.atPair (s 2) (s 0) U ∧ RawDifference M (s 3) (s 4) x y z ∧ M.mem z U)
    (by repeat first | apply dRawDifference | apply D.some | apply D.both |
      apply D.orderedEq | apply D.atPair | apply D.atom)
  refine ⟨E,fun n x y => ⟨?_,?_⟩⟩
  · intro p
    obtain ⟨i,w,hi,hw,e⟩ := hE.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    obtain ⟨a,b,ha,hb,ab⟩ := (hP _).mp hw
    obtain ⟨rfl,rfl⟩ := ordered_inj ab
    obtain ⟨x,y,z,U,xy,Uf,df,zU⟩ := (hE.2 _ _ hi hw).mp p
    obtain ⟨rfl,rfl⟩ := ordered_inj xy
    exact ⟨hi,ha,hb,((raw_difference_iff G ha hb).mp df).symm ▸ (map_at B.map Uf).symm ▸ zU⟩
  · rintro ⟨hn,hx,hy,v⟩
    exact (hE.2 _ _ hn ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).mpr
      ⟨x,y,_,_,rfl,(B.map.2 n hn).2,(raw_difference_iff G hx hy).mpr rfl,v⟩

/-- Symmetry, both translations and ordered triple composition. These
hold at all internally indexed levels. -/
theorem entourage_symmetries {t f : M.obj} (B : NormalCubeBasis G t f) :
    (∀ n x y, M.mem n M.omega → M.mem x G.carrier → M.mem y G.carrier →
      (M.mem (difference G x y) (M.app f n) ↔ M.mem (difference G y x) (M.app f n))) ∧
    (∀ n a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
      (M.mem (difference G x y) (M.app f n) ↔
       M.mem (difference G (G.prod a x) (G.prod a y)) (M.app f n))) ∧
    (∀ n a x y, M.mem n M.omega → M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
      (M.mem (difference G x y) (M.app f n) ↔
       M.mem (difference G (G.prod x a) (G.prod y a)) (M.app f n))) ∧
    (∀ n a b c d, M.mem n M.omega → M.mem a G.carrier → M.mem b G.carrier →
      M.mem c G.carrier → M.mem d G.carrier →
      M.mem (difference G a b) (M.app f (M.succ n)) →
      M.mem (difference G b c) (M.app f (M.succ n)) →
      M.mem (difference G c d) (M.app f (M.succ n)) → M.mem (difference G a d) (M.app f n)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n x y hn hx hy
    exact ⟨fun h => difference_inverse G hx hy ▸ B.symmetric n hn _ h,
      fun h => difference_inverse G hy hx ▸ B.symmetric n hn _ h⟩
  · intro n a x y ha hx hy
    rw [difference_left G ha hx hy]
  · intro n a x y hn ha hx hy
    have forward (a x y) (ha : M.mem a G.carrier) (hx : M.mem x G.carrier)
        (hy : M.mem y G.carrier) (p : M.mem (difference G x y) (M.app f n)) :
        M.mem (difference G (G.prod x a) (G.prod y a)) (M.app f n) :=
      (difference_right G ha hx hy).symm ▸ B.normal n hn _ _ (inverse_mem G ha) p
    refine ⟨forward a x y ha hx hy,fun v => ?_⟩
    have h := forward (G.inverse a) (G.prod x a) (G.prod y a)
      (inverse_mem G ha) (product_mem G hx ha) (product_mem G hy ha) v
    rw [a_right_cancel G hx ha,a_right_cancel G hy ha] at h
    exact h
  · intro n a b c d hn ha hb hc hd h₁ h₂ h₃
    have h := (B.next n hn).2 _ _ _ h₁ h₂ h₃
    rw [difference_chain G ha hb hc,difference_chain G ha hc hd] at h
    exact h

theorem entourage_cofinal {t f : M.obj} (h : MetrizableSIN G t) (B : NormalCubeBasis G t f)
    {x U : M.obj} (hx : M.mem x G.carrier) (hU : M.mem U t) (hxU : M.mem x U) :
    ∃ n, M.mem n M.omega ∧ ∀ y, M.mem y G.carrier →
      M.mem (difference G x y) (M.app f n) → M.mem y U := by
  have p : M.mem (G.prod x G.id) U := (unitR G hx).symm ▸ hxU
  obtain ⟨V,W,_,Wt,xV,eW,hVW⟩ := h.mul x G.id hx G.unit_mem U hU p
  obtain ⟨n,hn,sub⟩ := B.cofinal W ⟨Wt,eW⟩
  exact ⟨n,hn,fun y hy q => a_restore G hx hy ▸ hVW x _ xV (sub _ q)⟩

theorem entourage_separates {t f : M.obj} (h : MetrizableSIN G t) (B : NormalCubeBasis G t f)
    {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hne : x ≠ y) :
    ∃ n, M.mem n M.omega ∧ ¬M.mem (difference G x y) (M.app f n) := by
  obtain ⟨U,V,Ut,_,xU,yV,disj⟩ := h.hausdorff x y hx hy hne
  obtain ⟨n,hn,sub⟩ := entourage_cofinal G h B hx Ut xU
  exact ⟨n,hn,fun h => disj y (sub _ hy h) yV⟩

theorem entourage_open_section {t f : M.obj} (h : MetrizableSIN G t) (B : NormalCubeBasis G t f)
    {x n : M.obj} (hx : M.mem x G.carrier) (hn : M.mem n M.omega) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U ↔
      M.mem y G.carrier ∧ M.mem (difference G x y) (M.app f n) := by
  let V := M.app f n
  obtain ⟨U,read⟩ := M.cut G.carrier (push G.mul (push G.inv (push x (M.env V))))
    (fun s => ∃ z, RawDifference M (s 1) (s 2) (s 3) (s 0) z ∧ M.mem z (s 4))
    (D.some ((dRawDifference M 2 3 4 1 0).both (D.atom M 0 5)))
  have char (y) : M.mem y U ↔ M.mem y G.carrier ∧ M.mem (difference G x y) V := by
    refine (read y).trans (and_congr_right fun hy => ?_)
    exact ⟨fun ⟨z,p,hz⟩ => ((raw_difference_iff G hx hy).mp p).symm ▸ hz,
      fun h => ⟨_,(raw_difference_iff G hx hy).mpr rfl,h⟩⟩
  have Nx : M.mem x U := (char x).mpr ⟨hx,by
    unfold difference
    rw [invL G hx]
    exact B.identity n hn⟩
  have Vt := (B.map.2 n hn).1
  obtain ⟨Z,hZ⟩ := M.cut t (M.env U) (fun s => M.sub (s 0) (s 1)) (D.sub M 0 1)
  have eq : M.sUnion Z = U := by
    apply M.laws.ext
    intro y
    rw [M.laws.union_spec]
    refine ⟨fun ⟨W,p,q⟩ => ((hZ W).mp p).2 y q,fun p => ?_⟩
    obtain ⟨hy,hdy⟩ := (char y).mp p
    obtain ⟨A,W,_,Wt,ixA,yW,pair⟩ := h.mul (G.inverse x) y (inverse_mem G hx) hy V Vt hdy
    exact ⟨W,(hZ W).mpr ⟨Wt,fun z hz => (char z).mpr
      ⟨h.subsets W Wt z hz,pair _ _ ixA hz⟩⟩,yW⟩
  exact ⟨U,eq ▸ h.unions Z (fun W hW => ((hZ W).mp hW).1),Nx,char⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.difference_chain
#print axioms IU16410.SINMetric.coded_entourage_basis
#print axioms IU16410.SINMetric.entourage_symmetries
#print axioms IU16410.SINMetric.entourage_cofinal
#print axioms IU16410.SINMetric.entourage_separates

#print axioms IU16410.SINMetric.entourage_open_section

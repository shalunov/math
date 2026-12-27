import IU11121PlaneDiagram
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- Every product Borel event has a countable diagram in the same model. -/
theorem planar_diagram (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (ha : V.mem a d) :
    ∃ s, V.AtMost s V.omega ∧ Determines V i p Q s a := by
  obtain ⟨L,pool⟩ := union_set V (V.power p) (V.power (V.power p))
  obtain ⟨u,db⟩ := diagrams V i p Q L
  obtain ⟨f,mf,ev⟩ := first_map bi.2.1 prod
  obtain ⟨g,mg⟩ := second_map prod.1
  have lx : AxisValue V i p f true := ⟨mf.1,ev⟩
  have mx := db.axis pool prod.1 lx sq bi
  have my := db.axis pool prod.1 mg sq bi
  have sig := db.sigma pool prod.1
  have sub : V.sub d u := by
    apply prod.2.2.2 _ sig
    rintro e ⟨x,y,hx,hy,pr⟩
    obtain ⟨r,hr,rx⟩ := mx.2 _ hx
    obtain ⟨t,ht,ty⟩ := my.2 _ hy
    obtain ⟨w,hw,cap⟩ := cap_meas sig hr ht
    have xp := (V.laws.power_spec _ _).mp (bi.2.1.1 _ hx)
    have yp := (V.laws.power_spec _ _).mp (bi.2.1.1 _ hy)
    have eq : e = w := by
      apply V.laws.ext
      intro z
      rw [cap,rx,ty]
      constructor
      · intro m
        obtain ⟨x',y',x'x,y'y,rfl⟩ := (pr _).mp m
        have ix := xp _ x'x
        have iy := yp _ y'y
        have h := (prod_mem prod.1).mpr ⟨ix,iy⟩
        exact ⟨⟨h,by rwa [ev _ _ ix iy]⟩,h,by rw [mg.2 _ _ ix iy]; exact y'y⟩
      rintro ⟨⟨m,h⟩,_,k⟩
      obtain ⟨x',y',ix,iy,rfl⟩ := (prod.1 _).mp m
      rw [ev _ _ ix iy] at h
      rw [mg.2 _ _ ix iy] at k
      exact (prod_mem pr).mpr ⟨h,k⟩
    rwa [eq]
  obtain ⟨_,s,_,sm,det⟩ := (db a).mp (sub a ha)
  exact ⟨s,sm,det⟩

/-- The only variables of an evaluation are its two input reals and
the set of natural labels marked true. All other parameters are a root,
a unary relation, two binary relations and three ternary relations. -/
def Accepts (V : ZFCModel.{0}) (Q top left right diff joins child x y v : V.obj) :=
  V.sub top v ∧
  (∀ n q, V.atPair left n q → (V.mem n v ↔ V.mem q x)) ∧
  (∀ n q, V.atPair right n q → (V.mem n v ↔ V.mem q y)) ∧
  (∀ n m l, V.atPair diff n (V.ordered m l) → (V.mem n v ↔ V.mem m v ∧ ¬ V.mem l v)) ∧
  (∀ n m, V.atPair joins n m → (V.mem n v ↔ ∃ l, V.atPair child m l ∧ V.mem l v)) ∧
  (∀ n q, V.atPair left n q ∨ V.atPair right n q → V.mem q Q)

def LowerDiagram (V : ZFCModel.{0}) (i a Q root top left right diff joins child : V.obj) :=
  ∀ x y, V.mem x i → V.mem y i →
    (∃ v, V.sub v V.omega ∧ Accepts V Q top left right diff joins child x y v) ∧
    ∀ v, V.sub v V.omega → Accepts V Q top left right diff joins child x y v →
      (V.mem root v ↔ V.atPair a x y)

end
end IU11121.Spectra

import IU11122SafePrefixCeiling

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {L δ : V.obj}

theorem safe_section (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (book : OpenBook V S c J H) (len : LengthGraph V J h) (rq : RecipeQueries V J I T q)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (safe : SafeParameter V L q J h f y) (hm : 0 < M) :
    ∃ p s w u, OpenRecipeRun V S c J H p w u ∧ Totals V h p s ∧
      PrefixCeiling V s (frac 1 M) ∧ Small V η u M.val ∧
      ∀ z, V.mem z u ↔ SectionTest V q H f M.val z y := by
  obtain ⟨p,mp,rows⟩ := safe_recipe book.1 rq fin safe M.val
  obtain ⟨s,tot⟩ := length_totals len mp
  have ceil := safe_prefix_ceiling len fin safe hm mp (fun _ mi => (rows _ mi).2) tot
  obtain ⟨w,u,run⟩ := interpret_open_recipe rc book mp
  have cov : OpenCover V J H c u p w := ⟨run.events,fun _ m => (run.union _).mp m⟩
  obtain ⟨v,mv,sub,sm⟩ := measurable_length_enclosure hs law book len cov tot ceil
  refine ⟨p,s,w,u,run,tot,ceil,small_lower law.1 run.measured mv sub sm,?_⟩
  intro z
  rw [run.union]
  constructor
  · rintro ⟨j,mj,hit⟩
    rw [run.events.2.2 _ mj] at hit
    have nz : V.app p j ≠ openPad V := by
      intro eq
      rw [eq,decode_pad_iff.mp (book.2.2 _ (pad_mem book.1))] at hit
      exact V.laws.empty_spec _ hit
    obtain ⟨i,mi,fi,entry⟩ := (rows j mj).2 nz
    exact ⟨i,mi,⟨j,_,_,entry,(book.2.1.2 _ (mp.2 _ mj).1).2,hit⟩,fi⟩
  rintro ⟨i,mi,⟨j,a,e,entry,edge,hit⟩,fi⟩
  obtain ⟨m',j',a',_,mj,_,entry'⟩ := rq.entry mi
  obtain ⟨_,rfl,rfl⟩ := rq.unique entry entry'
  refine ⟨j,mj,?_⟩
  rw [run.events.2.2 _ mj,(rows j mj).1 a ⟨i,mi,fi,entry⟩,map_at book.2.1 edge]
  exact hit

theorem safe_section_factor (alg : Algebra V j x b) (mf : V.Map f V.omega b)
    (fac : SectionFactor V j x b μ S q H f X U t s y δ r ν g W a)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (all : ∀ v, V.mem v t → SafeParameter V L q J h f v)
    (mv : V.mem v a) : SafeParameter V L q J h g v := by
  have my := (V.laws.power_spec _ _).mp (fac.alg.2.1.1 _ fac.positive.1) _ mv
  obtain ⟨e,me,fill⟩ := filler alg fac.alg fac.sub
  have mx := (me.2 _ my).1
  have eq := right_inverse fac.alg fac.sub fac.projection.1 fac.bits me fill my
  have mt := (fac.condition _).mpr ⟨mx,by rw [eq]; exact mv⟩
  intro w mw fire
  apply all _ mt w mw
  intro i mi
  have m := ((fin _).mp mw).1 _ mi
  apply (fired_iff mf m).mpr
  apply (fac.tagRead _ m _).mpr
  rw [eq]
  exact ⟨mx,(fired_iff fac.tags m).mp (fire _ mi)⟩

end
end IU11122

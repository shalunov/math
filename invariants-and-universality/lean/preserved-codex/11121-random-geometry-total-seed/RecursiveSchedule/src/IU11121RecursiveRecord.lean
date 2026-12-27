import IU11121RecursivePatterns
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- A solved program evaluated with the specified two-dimensional law. -/
structure Evaluation (V : ZFCModel.{0}) (i b μ p d ρ A B C r : V.obj) : Prop where
  law : Law V i b μ p d ρ
  sol : Solution V i d A B C r
  ra : Rays V i A
  rb : Rays V i B
  child : ∀ n m, V.atPair C n m → V.mem m V.omega
  rank : Ranked V C

def RecordAt (V : ZFCModel.{0}) (T ρ s t a : V.obj) :=
  ∀ q, V.atPair T (V.ordered s t) q ↔ V.mem q (V.app ρ a)

def Records (V : ZFCModel.{0}) (i d ρ A B r L T : V.obj) :=
  ∀ s t, V.mem s L → V.mem t L →
    ∃ a, V.mem a d ∧ Pattern V i A B r s t a ∧ RecordAt V T ρ s t a

theorem record (ev : Evaluation V i b μ p d ρ A B C r)
    (sq : ProdSet V.toSets V.omega V.omega Q) (list : Lists V L)
    (pr : ProdSet V.toSets L L J) (pr' : ProdSet V.toSets J Q K) :
    ∃ T, V.sub T K ∧ Records V i d ρ A B r L T := by
  obtain ⟨T,hT⟩ := V.relate J Q (push i (push A (push B (push r (push d (V.env ρ))))))
    (fun z => ∃ s t a w, z 0 = V.ordered s t ∧ V.mem a (z 6) ∧
      Pattern V (z 2) (z 3) (z 4) (z 5) s t a ∧ V.atPair (z 7) a w ∧ V.mem (z 1) w)
    (by unfold Pattern Clear Below Avoid; sets16410)
  refine ⟨_,fun _ h => (pr' _).mpr (hT.1 _ h),?_⟩
  intro s t hs ht
  obtain ⟨a,ha,pa⟩ := pattern ev.law ev.sol ev.ra ev.rb ((list _).mp hs) ((list _).mp ht)
  have prob := ev.law.2.2.1
  obtain ⟨_,mr⟩ := prob.2.1
  refine ⟨a,ha,pa,?_⟩
  intro q
  rw [rel_all hT]
  constructor
  · rintro ⟨_,_,u,v,e,w,eq,he,pe,m,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain rfl := pattern_ext ev.law.2.1 ha he pa pe
    change V.atPair ρ a w at m
    rw [map_at mr m]
    exact h
  intro h
  obtain ⟨_,_,⟨hu,hv,_,eq⟩,_⟩ := ((prob.2.2.1 _ ha).2.1 _ h).1
  exact ⟨(prod_mem pr).mpr ⟨hs,ht⟩,(sq _).mpr ⟨_,_,hu,hv,eq⟩,
    s,t,a,_,rfl,ha,pa,(mr.2 _ ha).2,h⟩

theorem Records.at_pattern (rc : Records V i d ρ A B r L T)
    (prod : Product V.toSets i b i b p d) (hs : V.mem s L) (ht : V.mem t L)
    (ha : V.mem a d) (pa : Pattern V i A B r s t a) : RecordAt V T ρ s t a := by
  obtain ⟨_,he,pe,re⟩ := rc s t hs ht
  exact (pattern_ext prod he ha pe pa) ▸ re

def Same (V : ZFCModel.{0}) (T U s t : V.obj) :=
  ∀ q, V.atPair T (V.ordered s t) q ↔ V.atPair U (V.ordered s t) q

def Good (V : ZFCModel.{0}) (L T U X : V.obj) :=
  ∀ s t, V.mem s L → V.mem t L → V.sub s X → Same V T U s t

end
end IU11121.Spectra.Recursive

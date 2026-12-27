import IU11121GraphMorphism
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- A surjective sigma homomorphism on actual sets of the model, with
the inverse image of the countable ideal and the induced equivalence
on representatives. Neither quotient needs a choice of representatives. -/
def IdealCorrespondence (V : ZFCModel.{0}) (i b y c p d Q f J K : V.obj) :=
  GraphImage V i b y c p d f J K ∧
    (∀ a, V.mem a d → (V.AtMost (V.app K a) V.omega ↔ SmallPositive V i y Q a)) ∧
    (∀ a t u v r w, V.mem a d → V.mem t d → Diff V.toSets a t u → Diff V.toSets t a v →
      Diff V.toSets (V.app K a) (V.app K t) r → Diff V.toSets (V.app K t) (V.app K a) w →
      (V.AtMost r V.omega ∧ V.AtMost w V.omega ↔
        SmallPositive V i y Q u ∧ SmallPositive V i y Q v))

theorem quotient_read (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (ms : V.Map s i i) (sy : Sigma V.toSets y c) (pr : Product V.toSets i b y c p d)
    (sam : Sampler V.toSets i b l y c Q w e t) (hit : SectionHits V i l e s) :
    ∃ f J K, Read V.toSets i y s t f ∧ IdealCorrespondence V i b y c p d Q f J K ∧
      ∀ μ, Probability V.toSets i b μ → Atomless V.toSets i μ →
        GraphTests V.toSets i b y d μ Q f ∧ Realizes V.toSets i b y p d μ Q f := by
  obtain ⟨f,rf,ideal,sim⟩ := all_marginals lb na ms sy pr sam hit
  obtain ⟨J,K,img⟩ := graph_image lb.1.2.1 sy pr rf.1
  obtain ⟨_,_,_,r,_,_,diff,_⟩ := id img
  have eq (a) (ma : V.mem a d) : V.AtMost (V.app K a) V.omega ↔ SmallPositive V i y Q a := by
    rw [← ideal _ ma]
    constructor
    · intro sm
      exact ⟨_,fun z m => ((r _ ma z).mp m).1,sm,fun z mz t => (r _ ma z).mpr ⟨mz,t⟩⟩
    rintro ⟨h,_,sm,cover⟩
    refine ZFCModel.trans (M := V) (sub_bound ?_) sm
    intro z mz
    obtain ⟨zi,t⟩ := (r _ ma z).mp mz
    exact cover z zi t
  refine ⟨f,J,K,rf,⟨img,eq,?_⟩,sim⟩
  intro a t u v r w ma mt du dv dr dw
  have e₁ := V.laws.ext r (V.app K u) fun z => (dr z).trans (diff _ _ _ ma mt du z).symm
  have e₂ := V.laws.ext w (V.app K v) fun z => (dw z).trans (diff _ _ _ mt ma dv z).symm
  rw [e₁,e₂,eq _ (pr.2.1.2.2.1 _ _ _ ma mt du),eq _ (pr.2.1.2.2.1 _ _ _ mt ma dv)]

/-- Logical order of the common-seed conclusion. The same fixed map is
used before any kernel or first marginal is chosen. Existence of that
map and of the samplers remains work for the model construction. -/
theorem common_read (lb : Leb V.toSets i b l) (ms : V.Map s i i)
    (se : ∀ w e, Product V.toSets i b i b w e → SectionHits V i l e s)
    (sample : ∀ y c Q, Standard V.toSets i b y c → Kernel V.toSets i b y c Q →
      ∃ w e t, Sampler V.toSets i b l y c Q w e t) :
    CommonSeed V.toSets i b l := by
  refine ⟨s,ms,?_⟩
  intro y c p d Q std pr ker
  obtain ⟨w,e,t,sam⟩ := sample y c Q std ker
  obtain ⟨f,rf,all⟩ := simultaneous_read lb.1 ms std.2.1 pr sam (se _ _ sam.1)
  exact ⟨w,e,t,f,sam,rf,fun μ pm na => (all _ pm na).2⟩

end
end IU11121.Spectra

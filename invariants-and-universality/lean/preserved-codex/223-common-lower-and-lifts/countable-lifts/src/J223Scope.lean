import J223Law
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
variable {S₀ : M.obj}

/-- A simultaneous internal real-valued representative exists, and every
family of raw samplers with the specified marginals gives the same law on
all quotient subsets. Each family can use its own source and embeddings. -/
def IndependentSamples (M : Model.{u}) (I J a H : M.obj) :=
  (∀ p e, Emb M I p → Emb M J e → ∃ G, Selector M I J p e a H G ∧
    Realization M I J p a H (samplers M J e G) ∧ Lift M I J a H M.omega (samplers M J e G)) ∧
  ∀ L R q e, Lift M I J a H L R → Emb M L q → Emb M J e →
    (∀ B, Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B) ∨
      Null M M.omega (fun t => M.mem (rawVector M J L R q e t) B)) ∧
    (∀ L' R' q' e', Lift M I J a H L' R' → Emb M L' q' → Emb M J e' →
      rawLaw M J L R q e = rawLaw M J L' R' q' e') ∧
    (JointWith M I J a H L R q e ↔ JointLaw M I J a H) ∧
    (JointWith M I J a H L R q e ↔ law M I J a H = rawLaw M J L R q e) ∧
    (Pairwise M I J a H → law M I J a H = rawLaw M J L R q e)

theorem independent_samples (ad : AD M) (sec : Sections M) (tape : TapeLaw M)
    (zero : ZeroOne M) (c : CountableIn M I)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    IndependentSamples M I J a H := by
  refine ⟨fun _ _ hp he => raw_exists ad sec tape f hp he a,?_⟩
  intro L R q e l hq he
  have w := arbitrary_joint ad sec zero c f s l hq he
  exact ⟨raw_zero_one ad sec zero c f s l hq he,
    fun _ _ _ _ v u k => literal_equality ad sec zero c f s l v hq u he k,
    w,joint_eq f,fun h => (joint_eq f).mp (w.mpr (pairwise_joint ad sec c f s h))⟩

def Conclusion (M : Model.{u}) (I J a H S₀ : M.obj) :=
  Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
  (Pairwise M I J a H ↔ Apart M J S₀) ∧
  (Pairwise M I J a H → Samples M I J a H) ∧ IndependentSamples M I J a H

theorem from_readers (ad : AD M) (sec : Sections M) (tape : TapeLaw M)
    (zero : ZeroOne M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    Conclusion M I J a H S₀ := by
  obtain ⟨x,y,v,b,k⟩ := common_lower_of_readers ad sec c q f s
  exact ⟨x,y,v,b,k,independent_samples ad sec tape zero c f s⟩

theorem from_inputs (ad : AD M) (sec : Sections M) (tape : TapeLaw M)
    (zero : ZeroOne M) (sl : FiniteSlices M) (c : CountableIn M I) (q : CountableIn M J)
    (capture : ¬ FiniteIn M I → CaptureFor M I) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Conclusion M I J a H S₀ := by
  obtain ⟨S₀,s,h,x,y,v,b,k⟩ := common_lower_of_inputs ad sec zero sl c q capture a f
  exact ⟨S₀,s,h,x,y,v,b,k,independent_samples ad sec tape zero c f s⟩

end IU223FO.Path

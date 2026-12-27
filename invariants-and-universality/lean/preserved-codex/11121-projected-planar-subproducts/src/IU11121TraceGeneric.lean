import IU11121TraceFilter
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} (R : Presentation O) {G : Set V.obj}

def InternalPredicate (V : ZFCModel.{0}) (O : Forcing.Order V.toSets) (F : V.obj → Prop) :=
  ∃ A, ∀ p, O.valid p → (V.mem p A ↔ F p)

include R
theorem internal_forces (σ : ℕ → V.obj) (φ : Formula) :
    InternalPredicate V O (Forces O σ φ) := by
  obtain ⟨A,hA⟩ := V.cut R.carrier (push R.edges σ) _ (dInterpret V φ 1 0 (fun i => i+2))
  exact ⟨A,fun p hp => (hA _).trans ((and_iff_right ((R.valid _).mpr hp)).trans
    (interpret_iff R φ σ hp))⟩

theorem internal_bad (σ : ℕ → V.obj) (φ : Formula) :
    InternalPredicate V O (Bad O σ φ) := by
  obtain ⟨A,hA⟩ := V.cut R.carrier (push R.edges σ)
    (fun s => ∃ x, ∀ q, V.atPair (s 1) q (s 0) →
      ¬ Interpret V (s 1) (push x (fun i => s (i+2))) φ q) (by
    apply D.some
    apply D.every
    apply D.imp (D.atPair V 3 0 2)
    apply D.neg
    refine (dInterpret V φ 3 0 (fun | 0 => 1 | i+1 => i+4)).congr ?_
    intro e
    have eq : (fun i => e ((fun | 0 => 1 | i+1 => i+4) i)) =
        push (e 1) (fun i => e (i+4)) := by funext i; cases i <;> rfl
    rw [eq])
  refine ⟨A,fun p hp => (hA _).trans ((and_iff_right ((R.valid _).mpr hp)).trans ?_)⟩
  exact ⟨fun ⟨a,h⟩ => ⟨a,fun q le m => h q ((R.edge _ _).mpr le)
      ((interpret_iff R φ (push a σ) le.1).mpr m)⟩,
    fun ⟨a,h⟩ => ⟨a,fun q edge m => h q ((R.edge _ _).mp edge)
      ((interpret_iff R φ (push a σ) ((R.edge _ _).mp edge).1).mp m)⟩⟩

omit R in
theorem internal_decide {F : V.obj → Prop} (v : ∀ p ∈ G, O.valid p)
    (gr : ∀ A, ∃ p ∈ G, DecidesAt O (fun p => V.mem p A) p)
    (h : InternalPredicate V O F) : ∃ p ∈ G, DecidesAt O F p := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨p,m,hd⟩ := gr A
  exact ⟨p,m,hd.imp (hA _ (v p m)).mp fun w q le f => w q le ((hA _ le.1).mpr f)⟩

omit R
open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable {b' c' f' g' : V.obj}
variable (H : Data V j x b c f g) (K' : Data V i y b' c' f' g') (L' : Lens V j x i y h p)
variable (gen : Generic (randomOrder V.laws H.probability) G)
variable (B' : Presentation (randomOrder V.laws K'.probability))
include H K' L' gen

include B' in
theorem trace_generic : Generic (randomOrder V.laws K'.probability) (Trace V b' x p G) := by
  have gr := trace_ground H K' L' gen B'
  have v : ∀ a ∈ Trace V b' x p G, (randomOrder V.laws K'.probability).valid a :=
    fun _ m => trace_positive H K' L' gen m
  obtain ⟨a,ma,_⟩ := gr V.empty
  exact ⟨⟨a,ma⟩,v,fun _ ha _ le => trace_weaker H K' L' gen ha le,
    fun _ ha _ hd => trace_directed H K' L' gen ha hd,gr,
    fun σ φ => internal_decide v gr (internal_forces B' σ φ),
    fun σ φ => internal_decide v gr (internal_bad B' σ φ)⟩

end
end IU11121.Spectra

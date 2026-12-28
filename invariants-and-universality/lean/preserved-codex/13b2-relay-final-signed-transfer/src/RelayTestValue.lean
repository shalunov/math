import RelayMarks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def coneTest (V : ZFCModel.{0}) (A U R L a f F T K B z : V.obj) :=
  ∃ Y g N, graphEvaluation V U F Y g ∧ slotMarks V A R a f F g T N ∧ liftTest V K N B R L z

theorem cone_fo (A U R L a f F T K B z : Nat) :
    Uniform (fun V s => coneTest V (s A) (s U) (s R) (s L) (s a) (s f) (s F)
      (s T) (s K) (s B) (s z)) :=
  exF (exF (exF (con (ge_fo (U+3) (F+3) 2 1)
    (con (marks_fo (A+3) (R+3) (a+3) (f+3) (F+3) 1 (T+3) 0)
      (lift_test_fo (K+3) 0 (B+3) (R+3) (L+3) (z+3))))))

def exposed (V : ZFCModel.{0}) (A R a : V.obj) (G : Set V.obj)
    (e : Inclusion V E) (G₀ : E.obj) (f : V.obj) (F : Set E.obj) :=
  {p | activePoint V A R a G E (localValue e G₀ f) F p}

theorem cone_correct [Countable E.obj] (c : Collapse V H A U f forms)
    (m : Visible e G₀ (ownFilter V A f G)) (b : targetList V A R L p B)
    {W : Stock E} (M : Presentation (tripleOrder W)) {z : E.obj} :
    coneTest E (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f) G₀ M.carrier M.edges (e.j B) z ↔
    (tripleOrder W).valid z ∧ ∀ {F}, Generic (tripleOrder W) F → z ∈ F →
      coversTargets V A R L p (exposed V A R a G e G₀ f F) := by
  have u := trans_image e c.transitive
  constructor
  · rintro ⟨_,_,_,d,n,r,k,j⟩
    refine ⟨((M.edge _ _).mp r).1,?_⟩
    intro F g i
    have q := mark_image c m ((ge_iff u).mp d) n (fun _ t => (M.valid _).mpr (g.valid _ t))
    exact (target_match b (I := exposed V A R a G e G₀ f F)
      (fun _ y => ⟨y.1,y.2.1⟩) q).mpr ⟨fun _ a => carrier_test_sound M (k _ a) g i,
        fun _ a _ l => coherence_sound M j g i a l⟩
  rintro ⟨r,l⟩
  obtain ⟨Y,h,d⟩ := Read.evaluate u G₀
  obtain ⟨N,n⟩ := marks_exist E (e.j A) (e.j R) (e.j a) (e.j f) G₀ h M.carrier
  have ok {F} (g : Generic (tripleOrder W) F) (i : z ∈ F) :=
    (target_match b (I := exposed V A R a G e G₀ f F) (fun _ y => ⟨y.1,y.2.1⟩)
      (mark_image c m d n (fun _ t => (M.valid _).mpr (g.valid _ t)))).mp (l g i)
  exact ⟨_,_,_,(ge_iff u).mpr d,n,(M.edge _ _).mpr (self r),
    fun _ a => carrier_test_complete M (fun g i => (ok g i).1 _ a),
    coherence_complete M (fun g i => (ok g i).2)⟩

end IU13B2.Dyadic.InternalTree.Loom

import IU13BTraceEvaluator

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.InternalTree.SyntaxAll IU13B2.Dyadic.Cross
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

def Fits (V : ZFCModel.{0}) (c r W f D U : V.obj) :=
  V.mem r W ∧ ∀ x y, V.mem x c → V.mem y c →
    V.atPair f x y → (V.atPair U r x ↔ V.atPair D x y)

theorem fits_formula : Uniform (fun V w => Fits V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold Fits
  packetFO

def Signal (L : Presentation P) (g : Generic P G) (A f U r : M.obj) :=
  real (extension L g) (g.name r) ∧ ∀ x y, real M x → real M y →
    (extension L g).atPair (g.name f) (check L g x) (check L g y) →
    ((extension L g).atPair (g.name U) (g.name r) (check L g x) ↔ M.atPair A x y)

theorem signal_iff :
    Signal L g A f U r ↔ Fits (extension L g) (check L g (M.power M.omega)) (g.name r)
      ((extension L g).power (extension L g).omega) (g.name f) (check L g A) (g.name U) := by
  let e := checkInclusion L g
  apply and_congr_right
  intro _
  constructor
  · intro b x y i j t
    obtain ⟨x₀,m,rfl⟩ := (e.members _ _).mp i
    obtain ⟨y₀,n,rfl⟩ := (e.members _ _).mp j
    exact (b _ _ m n t).trans (e.graph _ _ _).symm
  exact fun b x y m n t =>
    (b _ _ ((e.mem _ _).mpr m) ((e.mem _ _).mpr n) t).trans (e.graph _ _ _)

theorem cone (t : Signal L g A f U r) :
    ∃ p ∈ G, Short.Trace L A f U r p ∧
      ∀ {H}, ∀ z : Generic P H, p ∈ H → real (extension L z) (z.name r) := by
  obtain ⟨φ,b⟩ := fits_formula
  obtain ⟨_,W,i⟩ := base_names L
  let v := fun a => (labels_total M L.carrier a).choose
  let u := push (v (M.power M.omega)) (push r (push W (push f (push (v A) (M.env U)))))
  have eq {H} (z : Generic P H) : φ.holds z.mem (z.name ∘ u) ↔ Signal L z A f U r := by
    rw [signal_iff]
    refine (b (extension L z) (z.name ∘ u)).trans ?_
    change Fits (extension L z) _ _ (z.name W) _ _ _ ↔ _
    rw [(i z).2]
    rfl
  obtain ⟨p,h,k⟩ := (g.truth _ _).mp ((eq g).mpr t)
  have yes {H} (z : Generic P H) (m : p ∈ H) := (eq z).mp ((z.truth _ _).mpr ⟨p,m,k⟩)
  exact ⟨p,h,fun _ z m => (yes z m).2,fun z m => (yes z m).1⟩

end IU13B1.TraceName

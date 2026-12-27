import ProductObstruction1796

/-! Test both directions of the induced topology on all finite words.
Each accuracy and each witnessing test can be chosen on Boolean pieces.
Only the images of the generators need to be given. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 IU179
universe u

abbrev Point := K.{u}.out × ℕ → Bool
abbrev Radius := {ε : ℝ // 0 < ε}

def truth (P : Point.{u} → Prop) : C.{u} :=
  ⨆ b : C.{u}, ⨆ (_ : ∀ z ∈ Cohen.carrier b, P z), b

theorem truth_le {P : Point.{u} → Prop} {b : C.{u}}
    (h : ∀ z, P z → z ∈ Cohen.carrier b) : truth P ≤ b :=
  iSup_le fun a => iSup_le fun ha => show Cohen.carrier a ⊆ Cohen.carrier b from
    fun z hz => h z (ha z hz)

theorem le_truth {P : Point.{u} → Prop} {b : C.{u}}
    (h : ∀ z ∈ Cohen.carrier b, P z) : b ≤ truth P :=
  le_iSup_of_le b (le_iSup_of_le h le_rfl)

structure Guest (Γ : Type u) where
  E : Point.{u} → Type u
  [normed : ∀ z, NormedAddCommGroup (E z)]
  [complete : ∀ z, CompleteSpace (E z)]
  v : ∀ z, Γ → E z

attribute [instance] Guest.normed Guest.complete

variable {Γ : Type u}

def Guest.cut (V : Guest Γ) (r : Radius) (w : List Γ) : C.{u} :=
  truth fun z => ‖(w.map (V.v z)).sum‖ < r.val

def matchTests (V : Guest Γ) (G : Host C.{u} K) (f : Γ → G.H) : C.{u} :=
  (⨅ i, ⨆ r, ⨅ w : List Γ, V.cut r w ⇨ G.test i (w.map f)) ⊓
  (⨅ r, ⨆ i, ⨅ w : List Γ, G.test i (w.map f) ⇨ V.cut r w)

def receivesValue (V : Guest Γ) (G : Host C.{u} K) : C.{u} :=
  ⨆ f, matchTests V G f

variable {X : Axis.{u}}

def sample (A : BitTable X) (z : Point.{u}) : Tables.{u} := by
  classical
  exact ⟨X,fun m x k => decide (z ∈ Cohen.carrier (A m x k))⟩

abbrev Gen (X : Axis.{u}) := (Tables.mk X (fun _ _ _ => false)).Coord

def rowWord (X : Axis.{u}) (m k : ℕ) (x : ∀ i, X m i) : List (Gen X) :=
  List.ofFn fun i => ⟨(m,k),i,erase x i⟩

def unitRadius : Radius := ⟨1,zero_lt_one⟩

theorem row_estimate (A : BitTable X) (V : Guest (Gen X)) {p : ℝ}
    (rec : ∀ z, Records (sample A z) p (V.v z))
    (m k : ℕ) (x : ∀ i, X m i) (r : Radius)
    (hm : ((↑(m+2 : ℕ) : ℝ) ^ (1/p - 1/2)) < r.val) :
    A m x k ≤ V.cut r (rowWord X m k x) ∧
    V.cut unitRadius (rowWord X m k x) ≤ A m x k := by
  classical
  have eq (z : Point.{u}) :
      ((rowWord X m k x).map (V.v z)).sum =
        ∑ i, V.v z ((sample A z).point m k x i) := by
    rw [rowWord,List.map_ofFn,Fin.sum_ofFn]
    rfl
  constructor
  · apply le_truth
    intro z hz
    rw [eq]
    exact ((rec z m k x).1 (decide_eq_true hz)).trans_lt hm
  · apply truth_le
    intro z hz
    rw [eq] at hz
    by_contra hn
    exact hz.not_ge ((rec z m k x).2 (decide_eq_false hn))

theorem test_failure {J : Type u} {G : J → Host C.{u} K} {A : BitTable X}
    (hb : testsBlocked G X A) (V : Guest (Gen X)) {p : ℝ} (hp : 2 < p)
    (rec : ∀ z, Records (sample A z) p (V.v z)) (a : J) :
    receivesValue V (G a) = ⊥ := by
  apply iSup_eq_bot.mpr
  intro f
  apply bot_unique
  unfold matchTests
  apply (inf_le_inf_left _ (iInf_le _ unitRadius)).trans
  rw [inf_iSup_eq]
  refine iSup_le fun i => ?_
  obtain ⟨d,hd⟩ := hb a i
  apply (inf_le_inf_right _ (iInf_le _ d.fine)).trans
  rw [iSup_inf_eq]
  refine iSup_le fun r => ?_
  obtain ⟨m,hm⟩ := smallRow hp r.property
  let b := (⨅ w : List (Gen X), V.cut r w ⇨ (G a).test d.fine (w.map f)) ⊓
    (⨅ w : List (Gen X), (G a).test i (w.map f) ⇨ V.cut unitRadius w)
  let L (t : Fin (m+2)) (y : Face (X m) t) (k : ℕ) := f ⟨(m,k),t,y⟩
  refine (hd m L b ?_).le
  intro x k
  let w := rowWord X m k x
  obtain ⟨lo,hi⟩ := row_estimate A V rec m k x r hm
  have small : b ⊓ V.cut r w ≤ (G a).test d.fine (w.map f) :=
    le_himp_iff.mp (inf_le_left.trans (iInf_le _ w))
  have large : b ⊓ (G a).test i (w.map f) ≤ V.cut unitRadius w :=
    le_himp_iff.mp (inf_le_right.trans (iInf_le _ w))
  have eq : List.ofFn (fun t => L t (erase x t) k) = w.map f := by
    rw [show w = rowWord X m k x from rfl,rowWord,List.map_ofFn]
    rfl
  rw [eq]
  exact le_antisymm (le_inf inf_le_left
    ((inf_le_inf_left _ lo).trans (small.trans (d.lower _))))
    (le_inf inf_le_left ((inf_le_inf_left _ (d.upper _)).trans (large.trans hi)))

end FixedCardinal.SectionHost

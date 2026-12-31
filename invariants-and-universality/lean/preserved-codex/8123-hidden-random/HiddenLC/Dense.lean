import CohenWords.Piece
import CohenWords.CatSearch
import CohenWords.Density
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace HiddenLC
open CohenWords
open FirstJump.Prescribed (OneGeneric)
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}
open FirstJump.Prescribed (family_semi jump_decides Compatible Meets sectionAt native_open)

/-- A jump-generic point lying in every member of a uniformly open
family has a neighborhood in which every member is dense. -/
theorem local_total (h : OneGeneric (jumpTape B) G)
    (p : Opens B P) (v : ∀ i, P G i) :
    ∃ u, Fits G u ∧ ∀ᶠ y in residual Tape, Fits y u → ∀ i, P y i := by
  obtain ⟨E,t,l⟩ := p
  let F (w : ℕ) := ∃ i, ¬Compatible (sectionAt E i) w
  have b : Semi (tapeOracle (jumpTape B)) F :=
    semi_ex (semi_check (by simpa only [Nat.unpair_pair] using ((jump_decides (family_semi t)).not.reindex (.pair .right .left))))
  obtain ⟨f,q,s⟩ := native_open b
  rcases h f q 0 with a|⟨k,a⟩
  · obtain ⟨w,y,i,z⟩ := (s G).mp a
    exact (z ⟨G,y,(l G i).mp (v i)⟩).elim
  obtain ⟨u,d,e⟩ := cover G k
  suffices z : ∀ᶠ y in residual Tape, ∀ i, Fits y u → P y i from ⟨u,e,z.mono fun _ t b i => t i b⟩
  apply eventually_countable_forall.mpr
  intro i
  apply (decide_open (Opens.topology ⟨E,t,l⟩ i)).mono
  rintro x (g|⟨j,g⟩) y
  · exact g
  obtain ⟨w,z,b⟩ := cover x j
  have o : F w := by
    refine ⟨i,fun ⟨r,c,m⟩ => Set.disjoint_left.mp g ?_ ((l r i).mpr m)⟩
    rw [← z,PiNat.mem_cylinder_iff]
    exact fun t v => tape_eq ((c t v).trans (b t v).symm)
  apply False.elim
  apply Set.disjoint_left.mp a _ ((s x).mpr ⟨w,b,o⟩)
  rw [← d,PiNat.mem_cylinder_iff]
  exact fun t v => tape_eq ((y t v).trans (e t v).symm)

def Prefix (X : PartTape) (k : ℕ) (V : Tape) :=
  ∀ i < k, X i (tapeNat V i)

def RichAt (B : Tape) (e u N k : ℕ) :=
  ∃ g v : Fin N → Tape, Function.Injective (fun i => addr k (v i)) ∧
    ∀ i, Fits (g i) u ∧ Prefix (program B e (g i)) k (v i)

def Rich (B : Tape) (e u : ℕ) :=
  ∀ N, ∀ᶠ k in atTop, RichAt B e u N k

theorem rich_of_new {e w : ℕ} (h : OneGeneric (jumpTape B) G)
    (x : program B e G = data V) (l : ¬ V ≤ₜ B) (y : Fits G w) :
    ∃ u, Fits G u ∧ win u ⊆ win w ∧ Rich B e u := by
  have p := program_given B e
  obtain ⟨z,a,q⟩ := local_total h ((p.read .id .zero).or (p.read .id (.const 1)))
    (by change Total (program B e G);rw [x];exact data_total V)
  obtain ⟨u,b,c⟩ := win_inside ((win_open w).inter (win_open z)) (show G ∈ win w ∩ win z from ⟨y,a⟩)
  refine ⟨u,b,fun _ t => (c t).1,?_⟩
  let U := {v | ∃ g, Fits g u ∧ program B e g = data v}
  have inf : U.Infinite := by
    intro f
    have sep (v : Tape) (a : v ∈ U \ {V}) :
        ∃ i, tapeNat v i ≠ tapeNat V i := by
      by_contra! s
      exact a.2 (funext fun i => tape_eq (s i))
    choose j dj using sep
    let sepSet (v : ↥(U \ {V})) := {g | program B e g (j v v.property) (tapeNat V (j v v.property))}
    have : Finite ↥(U \ {V}) := (show (U \ {V}).Finite from f.sdiff).to_subtype
    have op : IsOpen (⋂ v, sepSet v) := isOpen_iInter_of_finite fun v =>
      (p.read (.const _) (.const _)).topology 0
    have m : G ∈ ⋂ v, sepSet v := mem_iInter.mpr fun v => by unfold sepSet; simp only [mem_ofPred_eq,x];rfl
    obtain ⟨t,_,r⟩ := win_inside ((win_open u).inter op) (show G ∈ _ from ⟨b,m⟩)
    apply l
    apply dense_read p (program_fn B e) (w:=t)
    intro g ag
    rw [mem_closure_iff]
    intro W o gw
    obtain ⟨r',⟨a',w'⟩,h'⟩ := (dense_of_mem_residual q).inter_open_nonempty
      _ ((win_open t).inter o) ⟨g,ag,gw⟩
    obtain ⟨v,t'⟩ := (total_iff e (B ⊔ₜ r')).mp (h' (c (r a').1).2)
    refine ⟨r',w',?_⟩
    change program B e r' = data v at t'
    by_cases d : v = V
    · rwa [d] at t'
    let i : ↥(U \ {V}) := ⟨v,⟨r',(r a').1,t'⟩,d⟩
    have b' := mem_iInter.mp (r a').2 i
    change program B e r' _ _ at b'
    rw [t'] at b'
    exact (dj v i.property b').elim
  let z' := inf.natEmbedding U
  intro N
  let v : Fin N → Tape := fun i => z' i
  choose g hg using fun i : Fin N => (z' i).property
  have t : Function.Injective v := fun _ _ d => Fin.ext (z'.injective (Subtype.ext d))
  exact (separated_bins t).mono fun k d => ⟨g,v,fun _ _ m => d (congrArg Subtype.val m),
    fun i => ⟨(hg i).1,by rw [(hg i).2];exact fun _ _ => rfl⟩⟩

end HiddenLC

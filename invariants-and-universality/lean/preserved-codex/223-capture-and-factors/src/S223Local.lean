import S223Labels
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO

/-- Correctness on a single coded conull domain. -/
theorem localize (ad : AD M) (h : unary M H) (x : Real M)
    (s : AE M (fun y => card M (out H x y) = n)) :
    ∃ G, ∃ C E : Real M, IU821FO.Borel G C ∧ IU821FO.Small E ∧
      ∀ z y, ¬ IU821FO.AllOpen E z → IU821FO.Rel G z y → Labels (out H x z) n y := by
  obtain ⟨G,C,B,b,m,c⟩ := choose_labels ad h x n
  let P := fun z => card M (out H x z) = n ∧ ¬IU821FO.AllOpen B z
  have p : IU821FO.Region M P := by
    intro Γ A z hz
    apply D.and _ (IU821FO.allOpenD (RV.const B) hz).neg
    apply Num.eq _ (Num.const _)
    apply d_card
    unfold out
    cp223
  obtain ⟨E,e,r⟩ := conull_of_thin ad p ((raw_law ad p).mp (s.both (outside_small ad m)))
  exact ⟨G,C,E,b,e,fun z y u w => c z y (r _ u).2 w (r _ u).1⟩

def cut (x : Real M) (B : M.obj) :=
  pick M.empty (fun K => ∀ d, M.mem d K ↔ M.mem d B ∧ ¬ Cone M x d)

theorem cut_spec (x : Real M) (B d : M.obj) :
    M.mem d (cut x B) ↔ M.mem d B ∧ ¬Cone M x d := by
  obtain ⟨w,h⟩ := sep B (p:=fun d => ¬Cone M x d) (by fs222)
  rw [cut,pick_spec h (fun _ e => M.ext _ _ fun z => (e z).trans (h z).symm)]
  exact h d

/-- Keep only the entries which fail to compute the fixed base.
The new map is still an actual internal unary map at all arguments. -/
def pruneBase (x : Real M) (H : M.obj) :=
  array M (degreeSpace M) (fun d => cut x (read M H d))

theorem pruning (x : Real M) (H : M.obj) (z : Real M) (d : M.obj) :
    M.mem d (read M (pruneBase x H) (degree z)) ↔
      M.mem d (read M H (degree z)) ∧ ¬Cone M x d := by
  have u : V (base M) (fun w => cut x (read M H w)) := by
    apply V.pick (r:=fun w K => ∀ d, M.mem d K ↔ M.mem d (read M H w) ∧ ¬ Cone M x d)
      (V.const _)
    fs222
  rw [pruneBase,array_read (array_spec u) (degree_bound z),cut_spec]

theorem pruned (h : unary M H) (x : Real M) : unary M (pruneBase x H) := by
  intro z
  have s : M.sub (read M (pruneBase x H) (degree z)) (read M H (degree z)) :=
    fun _ u => ((pruning _ _ _ _).mp u).1
  exact ⟨fin_sub (h z).1 s,fun _ u => (h z).2 _ (s _ u)⟩

def Above (H : M.obj) (x : Real M) :=
  AE M (fun z => ∀ d, M.mem d (out H x z) → Cone M x d)

theorem positive_length (ad : AD M) (h : unary M H) (x : Real M) (v : ¬ Above H x) :
    ∃ n, 0 < n ∧ AE M (fun y => card M (out (pruneBase x H) x y) = n) := by
  obtain ⟨n,k⟩ := regular_size ad (pruneBase x H) x
  refine ⟨n,?_,k⟩
  apply byContradiction
  intro l
  apply v
  apply k.imp
  intro z e d hd
  apply byContradiction
  intro bad
  apply l
  rw [← e]
  apply (card_nonempty ((pruned h x (join x z)).1)).mp
  exact ⟨d,(pruning _ _ _ _).mpr ⟨hd,bad⟩⟩

end IU223FO.Slice

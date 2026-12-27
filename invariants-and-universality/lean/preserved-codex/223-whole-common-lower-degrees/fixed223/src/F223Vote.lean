import F223Link
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

/-- A finite list of eligible coalitions. The condition used in soundness
is pairwise intersection. There is no test for absence of a child. -/
def Seat (Q q a : N M) := look (look Q q) a = 0
def Cross (m Q : N M) := ∀ q, q < lo Q → ∀ t, t < lo Q →
  ∃ a, a < m ∧ Seat Q q a ∧ Seat Q t a

def node (n p q : N M) := cp n (cp p q)
def Mark (w j : N M) := j < lo w ∧ look w j = 0
def Lead (j : N M) := bx (lo (lo (lo (hi j)))) (lo (lo (hi (hi j))))
def Next (B w j a k : N M) :=
  Mark w k ∧ S (lo k) = lo j ∧
  Link B (lo w) a (lo (hi j)) (lo (hi k)) ∧ Link B (lo w) a (hi (hi j)) (hi (hi k))

def RuleAt (B m Q v w j : N M) :=
  (lo j = 0 ∧ Lead j = v) ∨
  (lo j ≠ 0 ∧ ∃ q, q < lo Q ∧ ∀ a, a < m → Seat Q q a →
    ∃ k, k < lo w ∧ Next B w j a k)

/-- A certificate is a finite verified subgraph. Children may be shared.
Every used edge goes down exactly one level. -/
def Chart (B m Q v w : N M) :=
  ∀ j, j < lo w → look w j = 0 → RuleAt B m Q v w j

theorem next_test {a j k : Fn M} (B : N M) (hw : Computes o p)
    (hj : Computes o j) (ha : Computes o a) (hk : Computes o k) :
    Tests o (fun i => Next B (p i) (j i) (a i) (k i)) := by
  unfold Next Mark
  apply Tests.and
  · vt223
  apply Tests.and
  · vt223
  apply Tests.and <;> apply link_test <;> vt223

theorem rule_test (B m Q : N M) (hv : Computes o v') (hw : Computes o p)
    (hj : Computes o q) :
    Tests o (fun i => RuleAt B m Q (v' i) (p i) (q i)) := by
  unfold RuleAt Lead Seat
  apply Tests.or
  · vt223
  apply Tests.and
  · exact (Tests.zero hj.left).not
  apply test_exists
  · apply Tests.allBelow
    · apply Tests.imp
      · vt223
      apply test_exists
      · apply next_test <;> vt223
      · vt223
    · vt223
  · vt223

theorem chart_test (B m Q : N M) (hv : Computes o v') (hw : Computes o p) :
    Tests o (fun i => Chart B m Q (v' i) (p i)) := by
  unfold Chart
  apply Tests.allBelow
  · apply Tests.imp
    · vt223
    apply rule_test <;> vt223
  · vt223

theorem chartD {j k : Γ → N M} (B m Q : N M) (hv : Num A j) (hw : Num A k) :
    D A (fun u => Chart B m Q (j u) (k u)) := by
  have d := tests_definable
    (chart_test (o:=fun _ => 0) B m Q Computes.ident.left Computes.ident.right) (hv.cp hw)
  simpa only [lo_cp,hi_cp] using d

def Includes (w v : N M) := lo w ≤ lo v ∧ ∀ j, Mark w j → Mark v j

theorem next_mono {j a k : N M} (h : Next B w j a k) (e : Includes w b) :
    Next B b j a k :=
  ⟨e.2 _ h.1,h.2.1,link_raise h.2.2.1 e.1,link_raise h.2.2.2 e.1⟩

theorem rule_mono {j : N M} (h : RuleAt B m Q v₀ w j) (e : Includes w b) :
    RuleAt B m Q v₀ b j := by
  rcases h with l|⟨n,q,k,t⟩
  · exact .inl l
  refine .inr ⟨n,q,k,fun a ha s => ?_⟩
  obtain ⟨y,i,z⟩ := t a ha s
  exact ⟨y,tll i e.1,next_mono z e⟩

theorem chart_at {j : N M} (h : Chart B m Q v₀ w) (t : Mark w j) : RuleAt B m Q v₀ w j :=
  h j t.1 t.2

theorem markD {j k : Γ → N M} (hw : Num A j) (hk : Num A k) :
    D A (fun u => Mark (j u) (k u)) :=
  (hk.lt hw.lo).and ((hw.look hk).eq (Num.const _))

theorem draw {P : N M → Prop} (d : LocalPred M P) (l : ∀ j, P j → j < L) :
    ∃ w, lo w = L ∧ ∀ j, Mark w j ↔ P j := by
  have c : Inside (fun i => if P i then (0 : N M) else 1) :=
    graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  refine ⟨_,lo_tab L (fun i => if P i then (0 : N M) else 1),fun j => ?_⟩
  unfold Mark
  rw [lo_tab]
  exact ⟨fun ⟨a,h⟩ => byContradiction (fun u => nz (by
    rw [look_tab c a,ite_eq_right u] at h; exact h)),
    fun p => ⟨l j p,(look_tab c (l j p)).trans (ite_eq_left p)⟩⟩

theorem unite (h : Chart B m Q v₀ w) (g : Chart B m Q v₀ b) :
    ∃ v, Chart B m Q v₀ v ∧ Includes w v ∧ Includes b v := by
  let P := fun j => Mark w j ∨ Mark b j
  have d : LocalPred M P := fun j => (markD (Num.const _) j).or (markD (Num.const _) j)
  obtain ⟨v,l,a⟩ := draw (L:=plus (lo w) (lo b)) d
    (fun _ s => s.elim (fun t => tll t.1 (leP _ _)) (fun t => tll t.1 (leQ _ _)))
  have x : Includes w v := ⟨by rw [l]; exact leP _ _,fun j s => (a j).mpr (.inl s)⟩
  have y : Includes b v := ⟨by rw [l]; exact leQ _ _,fun j s => (a j).mpr (.inr s)⟩
  exact ⟨v,fun j i z => ((a j).mp ⟨i,z⟩).elim
    (fun t => rule_mono (chart_at h t) x) (fun t => rule_mono (chart_at g t) y),x,y⟩

end IU223FO.Fixed

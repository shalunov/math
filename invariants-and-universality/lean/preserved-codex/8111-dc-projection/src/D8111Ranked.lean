import D8111Ranks

/-! Well-foundedness is equivalent to an internal membership descent
certificate. The backwards implication needs only decrease on the
actual search edges. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def Decreases (r : Real M) (G : M.obj) :=
  ∀ i j, Search r i j → M.mem (read M G j.v) (read M G i.v)
def Ranking (r : Real M) (G : M.obj) :=
  ExactSeq M G ∧ ∀ i, RanksAt r G i

variable {r : Real M} {G : M.obj}
theorem Ranking.decreases (h : Ranking r G) : Decreases r G :=
  fun i j t => (h.2 i _).mpr ⟨j,t,rfl⟩

theorem ranking_exists (o : InductiveOrder (Search r)) : ∃ G : M.obj, Ranking r G := by
  obtain ⟨G,g,e⟩ := exact_seq (f:=rankValue r) (rankD (RV.const r) (Num.norm (V.root M)))
  refine ⟨G,g,fun i z => ?_⟩
  rw [e,(known_eq o (ranks_total o i)).2]
  exact exists_congr fun j => and_congr_right fun _ => by rw [e]

theorem ranked_induction (h : Decreases r G) : InductiveOrder (Search r) := by
  intro X step i
  apply not_not.mp
  intro e
  let n := Num.norm (V.root M)
  obtain ⟨Y,t⟩ := sep M.omega (n.v.mem (V.const X)).neg
  obtain ⟨Z,k⟩ := replace Y ((V.const G).rd (V.root M))
  have z (j : N M) (b : ¬readN X j) : M.mem (read M G j.v) Z :=
    (k _).mpr ⟨j.v,(t _).mpr ⟨j.ok,by rwa [asN_v]⟩,rfl⟩
  have nonempty : Z ≠ M.empty := by
    intro w
    exact M.empty_spec _ (w ▸ z i e)
  obtain ⟨v,m,f⟩ := M.foundation Z nonempty
  obtain ⟨a,u,rfl⟩ := (k _).mp m
  obtain ⟨l,p⟩ := (t _).mp u
  let j : N M := ⟨a,l⟩
  have b : ¬readN X j := by
    change ¬ M.mem (asN M j.v).v X at p
    rwa [asN_v] at p
  exact b (step j fun q c => not_not.mp fun g => f _ (h j q c) (z q g))

theorem empty_ranked {W : M.obj} {side : Prop} {s : Fn M} (d : CounterCode W side s r) :
    (∀ p, ¬counter W side s p) ↔ ∃ G : M.obj, Ranking r G :=
  (emptiness_iff d).trans ⟨ranking_exists, fun ⟨_,h⟩ => ranked_induction h.decreases⟩
theorem ranked_strategy (dc : DC M) {W : M.obj} (b : (plays M).Borel (WinSet M W))
    (side : Prop) :
    Wins M W side ↔ ∃ s : Fn M, Inside s ∧ ∃ r, CounterCode W side s r ∧
      ∃ G : M.obj, Ranking r G := by
  rw [strategy_iff dc b]
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨ranking_exists, fun ⟨_,h⟩ => ranked_induction h.decreases⟩

end IU8111DC

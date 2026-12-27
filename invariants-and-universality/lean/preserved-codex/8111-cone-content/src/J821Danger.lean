import J821Bank
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {s : Fn M} {R : M.obj} {B : Real M} {k : N M}
def loss (s : Fn M) (k n i j v : N M) :=
  Hit (finiteOpen (runII s (paired (unword j) (unword v)) i)) (exponent k i) n
def oneRow (s : Fn M) (k n i j : N M) := combine (loss s k n i j) (S i)
def layer (s : Fn M) (k n i : N M) := combine (oneRow s k n i) (S i)
theorem lossD {r v : Γ → N M} (h : Inside s) (b : Num A i)
    (c : Num A j) (d : Num A r) (e : Num A v) (k n : N M) :
    D A (fun a => loss s k n (i a) (j a) (r a) (v a)) := by
  let p := pairedD (unwordD c) (unwordD d)
  exact hitD (finiteOpenD ((runIID h p).call b))
    ((Num.const k).add (b.s.add (b.s.add b.s))) (Num.const _) e

theorem oneRowD {r : Γ → N M} (h : Inside s) (b : Num A i)
    (c : Num A j) (e : Num A r) (k n : N M) :
    D A (fun a => oneRow s k n (i a) (j a) (r a)) := by
  apply D.exN
  let v := Num.norm (V.last A)
  exact (levelD b.s.up v).and (lossD h b.up c.up v e.up k n)
theorem layerD (h : Inside s) (k n : N M) : SeqDef M (layer s k n) := by
  intro Γ A i j b e
  apply D.exN
  let v := Num.norm (V.last A)
  exact (levelD b.s.up v).and (oneRowD h b.up v e.up k n)

theorem loss_level (s : Fn M) (k n i j v w : N M) (e : loss s k n i j v w) :
    Level n w := hit_level e
theorem row_level (s : Fn M) (k n i j w : N M) (e : oneRow s k n i j w) :
    Level n w := by
  obtain ⟨_,_,t⟩ := e
  exact hit_level t
theorem layer_level (s : Fn M) (k n i w : N M) (e : layer s k n i w) :
    Level n w := by
  obtain ⟨_,_,_,_,t⟩ := e
  exact hit_level t

theorem layer_budget (hs : Inside s) (h : IIWins R B k s) (n i : N M) :
    stretch (count (layer s k n i)) (plus k (S i)) ≤ pow n := by
  have d : SeqDef M (oneRow s k n i) :=
    fun a b => oneRowD hs (Num.const _) a b k n
  apply sized_cover (m:=S i)
    (finite_level (SeqDef.row (F:=layer s k n) (layerD hs k n) i) (layer_level s k n i))
    d (row_level s k n i) _ (fun _ => id)
  intro j _
  have u : SeqDef M (loss s k n i j) :=
    fun a b => lossD hs (Num.const _) (Num.const _) a b k n
  apply sized_cover (m:=S i) (finite_level (d.row j) (row_level s k n i j))
    u (loss_level s k n i j) _ (fun _ => id)
  intro v _
  have q := (legal_iff _ _).mp (II_legal hs h (paired_in (unword j) (unword v)) i) n
  rw [add_assoc (plus k _),add_assoc k]
  exact q

theorem danger_bound (hs : Inside s) (h : IIWins R B k s)
    {U : Real M} (u : ∀ j w, Mark U j w ↔ danger s w) : Bound U k := by
  apply (bound_iff _ _).mpr
  intro n
  apply geom_cover (hit_count U k n) (hit_pred U k n)
    (layerD hs k n) (layer_level _ _ _) (layer_budget hs h n)
  rintro w ⟨x,rfl,t,l,m,d⟩
  obtain ⟨i,a,b,e⟩ := (u _ _).mp m
  have q := II_causal hs (paired_in a b) (paired_in _ _) (paired_pre a b (S i))
  rw [q] at e
  exact ⟨i,Cyl a (S i),⟨a,rfl⟩,Cyl b (S i),⟨b,rfl⟩,x,rfl,t,l,
    (finiteOpen_mark _ _ _).mpr e,d⟩

def Large (B : Real M) (k : N M) :=
  ∀ U : Real M, Bound U k → ∃ a, ¬ OpenAt B 0 a ∧ ¬ OpenAt U k a

/-- Positive closed input, witnessed by failure of a fixed open budget. -/
theorem first_wins (ad : AD M) (r : Total M R) (b : Large B k) :
    ∃ s, Inside s ∧ IWins R B k s := by
  rcases solovay_determined ad R B k with h|⟨s,hs,h⟩
  · exact h
  obtain ⟨U,u⟩ := danger_code hs
  obtain ⟨a,v,w⟩ := b U (danger_bound hs h u)
  exact (w (II_cover hs h r u a v)).elim

end IU821FO


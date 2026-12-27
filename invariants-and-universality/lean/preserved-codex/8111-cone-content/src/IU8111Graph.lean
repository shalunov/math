import IU8111Borel

/-! Borel graph with countable sections immediately before the
Lusin–Novikov projection in the ZF+DC clause. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def firstObj (M : Model.{u}) (z : M.obj) := pick M.empty (fun x => ∃ y, z = M.ordered x y)
def secondObj (M : Model.{u}) (z : M.obj) := pick M.empty (fun y => ∃ x, z = M.ordered x y)
@[simp] theorem fst_pair (x y : M.obj) : firstObj M (M.ordered x y) = x :=
  pick_spec (p:=fun a => ∃ b, M.ordered x y = M.ordered a b)
    ⟨y,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj (M:=M) e).1.symm)
@[simp] theorem snd_pair (x y : M.obj) : secondObj M (M.ordered x y) = y :=
  pick_spec (p:=fun b => ∃ a, M.ordered x y = M.ordered a b)
    ⟨x,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj (M:=M) e).2.symm)

variable {f : Γ → M.obj}
theorem fstD (h : V A f) : V A (fun a => firstObj M (f a)) := by
  apply V.pick (r:=fun a x => ∃ y, f a = M.ordered x y) (V.const _)
  apply D.ex
  exact h.up.up.eq ((V.last A).up.ord (V.last A.up))
theorem sndD (h : V A f) : V A (fun a => secondObj M (f a)) := by
  apply V.pick (r:=fun a y => ∃ x, f a = M.ordered x y) (V.const _)
  apply D.ex
  exact h.up.up.eq ((V.last A.up).ord (V.last A).up)

abbrev Seq (M : Model.{u}) := {p : Fn M // Inside p}
abbrev Plays (M : Model.{u}) := Seq M × Seq M
abbrev Triple (M : Model.{u}) := Plays M × Real M

def square (M : Model.{u}) : Chart M where
  X := Real M × Real M
  addr := fun x => M.ordered x.1.v x.2.v
  box := M.power (M.power (M.power M.omega))
  bound := fun x => pair_bound ((M.power_spec _ _).mpr x.1.sub) ((M.power_spec _ _).mpr x.2.sub)
  near := fun x y n => Agree x.1 y.1 n ∧ Agree x.2 y.2 n

def plays (M : Model.{u}) : Chart M where
  X := Plays M
  addr := fun x => M.ordered (graphOf x.1.val) (graphOf x.2.val)
  box := M.power (M.power (M.power (M.power (M.power M.omega))))
  bound := fun x => pair_bound (graph_bound x.1.2.graph) (graph_bound x.2.2.graph)
  near := fun x y n => Prefix x.1.val y.1.val n ∧ Prefix x.2.val y.2.val n

def triple (M : Model.{u}) : Chart M where
  X := Triple M
  addr := fun z => M.ordered ((plays M).addr z.1) z.2.v
  box := M.power (M.power (M.sUnion (M.pair (plays M).box (M.power M.omega))))
  bound := fun z => pair_bound
    ((M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(plays M).bound z.1⟩)
    ((M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.power_spec _ _).mpr z.2.sub⟩)
  near := fun x y n => (plays M).near x.1 y.1 n ∧ Agree x.2 y.2 n

def pullObj (M : Model.{u}) (w : M.obj) :=
  M.ordered (outcome (val M (firstObj M (firstObj M w)))
    (val M (secondObj M (firstObj M w)))).v (secondObj M w)

def evalPair (M : Model.{u}) : Chart.Continuous (triple M) (square M) where
  map := fun z => (outcome z.1.1.val z.1.2.val,z.2)
  raw := pullObj M
  defn := by
    intro Γ A f h
    let p := FnV.rd (fstD (fstD h))
    let q := FnV.rd (sndD (fstD h))
    have d : FnV A (fun a => responseBits (val M (firstObj M (firstObj M (f a))))) :=
      (p.up.call (Num.norm (V.last _)).s).lo
    exact (q.tape.join d.tape).v.ord (sndD h)
  correct := by
    rintro ⟨⟨⟨p,h⟩,⟨q,g⟩⟩,r⟩
    change pullObj M (M.ordered (M.ordered (graphOf p) (graphOf q)) r.v) =
      M.ordered (outcome p q).v r.v
    simp only [pullObj,fst_pair,snd_pair,h.graph.fun_eq,g.graph.fun_eq]
  mod := by
    intro x n
    refine ⟨S n,fun y a => ?_⟩
    exact ⟨continuous_outcome x.1.1.2 x.1.2.2 n y.1.1.2 y.1.2.2 a.1.1 a.1.2,
      a.2.mono (.inr (next _))⟩

def BorelIncidence (M : Model.{u}) (F : M.obj) :=
  (square M).Borel (fun z => Member M F z.1 z.2)
def Witnesses (M : Model.{u}) (F : M.obj) (z : Triple M) :=
  Avoids M F z.1.1.val z.1.2.val z.2

theorem witnesses_borel (F : M.obj) (h : BorelIncidence M F) :
    (triple M).Borel (Witnesses M F) := by
  let T := fun z : M.obj => Trapped (val M (firstObj M (firstObj M z))) (view M (secondObj M z))
  have d : D (base M) T := by
    let root := V.root M
    let p := FnV.rd (fstD (fstD root))
    let w := RV.view (sndD root)
    apply D.or (bannedD (p.call (Num.const 0)) w)
    apply D.exN
    exact bannedD (laterD p.up (Num.norm (V.last _))) w.up
  have e (z : Triple M) : T ((triple M).addr z) ↔ Trapped z.1.1.val z.2 := by
    change Trapped (val M (firstObj M (firstObj M (M.ordered
      (M.ordered (graphOf z.1.1.val) (graphOf z.1.2.val)) z.2.v))))
        (view M (secondObj M (M.ordered ((plays M).addr z.1) z.2.v))) ↔ _
    simp only [fst_pair,snd_pair,z.1.1.2.graph.fun_eq,view_eq]
  have op : (triple M).IsOpen (fun z => Trapped z.1.1.val z.2) := by
    intro x t
    obtain ⟨n,g⟩ := open_trapped t
    exact ⟨n,fun y a => g _ _ a.1.1 a.2⟩
  exact Chart.closed_inter ((evalPair M).preimage h) op d e

theorem witnesses_countable (F : M.obj) (h : Sections M F) (p : Plays M) :
    AtMostCountable M (fun r => Witnesses M F (p,r)) := thin (M:=M) (F:=F) h p.1.val p.2.val

theorem legal_closed (M : Model.{u}) (k a : N M) :
    (plays M).IsOpen (fun p => ¬ LegalPlay k a p.1.val) := by
  intro x h
  obtain ⟨n,t⟩ := closed_legal h
  exact ⟨n,fun y g => t _ g.1⟩

end IU8111

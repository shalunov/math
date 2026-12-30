import RelayAlignedRelabelNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- The root range and the given support generators span this stage.
The final clause asks for single-valuedness only at the generator. -/
def NominalSpan (V : ZFCModel.{0}) (A₀ A ρ G : V.obj) :=
  ∀ y, V.mem y A →
    (∃ x, V.mem x A₀ ∧ V.app ρ x = y) ∨
    ∃ g t, V.mem g A₀ ∧ V.mem t G ∧ V.mem t A ∧ V.atPair (V.app ρ g) t y ∧
      ∀ b, V.atPair (V.app ρ g) t b → b = y

theorem actual_aligned_unique_at {X Y p g t y : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (gx : M.mem g X) (tt : M.mem t X) (yx : M.mem y X)
    (uniq : ∀ b, M.atPair g t b → b = y) :
    ∀ b, M.mem b Y → M.atPair (M.app p g) (M.app p t) b → b = M.app p y := by
  have adm : Adm M (fun Z v => ∀ b, M.mem b Z → graphIn M Z (v 0) (v 1) b → b = v 2) := by
    have a := graphIn_adm M 0 1 3 (by decide) (by decide) (by decide)
    refine ((a.imp (Emb.equal M 3 2)).all 3).congr ?_
    intro Z v
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have move := (el.transfer3 adm gx tt yx).mp
    (fun b bx gb => uniq _ ((graphIn_iff tx gx tt bx).mp gb))
  intro b by' gb
  exact move _ by' ((graphIn_iff ty (el.1.2 _ gx).1 (el.1.2 _ tt).1 by').mpr gb)

/-- Recover the entire incoming restriction from the prescribed root
and the support generators. No comparison at other points is assumed. -/
theorem actual_aligned_span
    {A₀ A ρ G : V.obj} {X Y p Q c : M.obj}
    (e : Inclusion V M) (ta : V.isTrans A) (rm : V.Map ρ A₀ A)
    (span : NominalSpan V A₀ A ρ G) (el : Elementary M X Y p)
    (tx : M.isTrans X) (ty : M.isTrans Y) (aq : M.atPair p (e.j A) Q)
    (ce : Elementary M (e.j A) Q c)
    (root : ∀ g, V.mem g A₀ → M.app c (e.j (V.app ρ g)) = M.app p (e.j (V.app ρ g)))
    (labels : ∀ t, V.mem t G → V.mem t A → M.app c (e.j t) = M.app p (e.j t)) :
    M.sub c p := by
  have trA := trans_image e ta
  have ax := (pair_domain el.1 aq).1
  have tq : M.isTrans Q := (map_at el.1 aq) ▸ el.map_trans ty ax trA
  intro u uc
  obtain ⟨x,xa,rfl⟩ := ce.1.1 _ uc
  obtain ⟨y,ya,rfl⟩ := (e.members _ _).mp xa
  have yx := tx _ ax _ xa
  have val : M.app c (e.j y) = M.app p (e.j y) := by
    rcases span _ ya with ⟨g,ga,rfl⟩|⟨g,t,ga,tg,ta',gy,uniq⟩
    · exact root _ ga
    have rg := (e.mem _ _).mpr (rm.2 _ ga).1
    have tA := (e.mem _ _).mpr ta'
    have hit := elementary_atPair_image ce trA tq rg tA xa ((e.graph _ _ _).mpr gy)
    rw [root _ ga,labels _ tg ta'] at hit
    refine actual_aligned_unique_at el tx ty (tx _ ax _ rg) (tx _ ax _ tA) yx ?_ _
      (ty _ (pair_domain el.1 aq).2 _ (ce.1.2 _ xa).1) hit
    intro b gb
    obtain ⟨s,d,eq,rfl,sd⟩ := actual_inclusion_graph_entry e gb
    obtain rfl := e.inj _ _ eq
    exact congrArg e.j (uniq _ sd)
  rw [val]
  exact (el.1.2 _ yx).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets

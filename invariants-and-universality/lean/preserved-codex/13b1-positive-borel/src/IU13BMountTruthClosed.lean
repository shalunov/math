import IU13BMountTruthProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

theorem Local.neg_mem (h : Local M X) (ux : M.mem U X)
    (dx : M.mem D X) (d : minus M U D E) : M.mem E X ∧ M.sub E U := by
  obtain ⟨B,bx,p⟩ := h.sep ux dx (fun _ D s => ¬ M.mem s D) (member M 4 2).neg
  have e : B = E := M.laws.ext _ _ (fun s => (p _).trans (d _).symm)
  exact ⟨e ▸ bx,fun _ a => ((d _).mp a).1⟩

theorem Local.meet_mem (h : Local M X) (dx : M.mem D X) (du : M.sub D U)
    (ex : M.mem E X) (d : meet M D E B) : M.mem B X ∧ M.sub B U := by
  obtain ⟨C,cx,p⟩ := h.sep dx ex (fun _ E s => M.mem s E) (member M 4 2)
  have e : C = B := M.laws.ext _ _ (fun s => (p _).trans (d _).symm)
  exact ⟨e ▸ cx,fun _ a => du _ ((d _).mp a).1⟩

/-- The internal subfamilies of the actual word stock are closed under
all four operations of the elementary-map language, for internal n. -/
theorem Local.truth_closed (h : Local M X) (nw : M.mem n M.omega)
    (ax : M.mem A X) (c : codes M n A U) :
    ∃ H, Closed M n A A U U H ∧
      ∀ D E, M.atPair H D E → M.mem D X ∧ M.mem E X := by
  have nx := h.trans _ h.nat _ nw
  have ux := h.codes_mem nw ax c
  obtain ⟨W,_,r⟩ := h.code_power nw ax c
  obtain ⟨H,p⟩ := M.cartesian W W
  have edge D E : M.atPair H D E ↔ (M.mem D X ∧ M.sub D U) ∧ (M.mem E X ∧ M.sub E U) := by
    constructor
    · intro g
      obtain ⟨_,_,a,b,e⟩ := (p _).mp g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨(r _).mp a,(r _).mp b⟩
    exact fun g => (p _).mpr ⟨_,_,(r _).mpr g.1,(r _).mpr g.2,rfl⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,fun _ _ e => ⟨((edge _ _).mp e).1.1,((edge _ _).mp e).2.1⟩⟩
  · intro i j a b D E t
    apply (edge _ _).mpr
    rcases t with ⟨d,e⟩|⟨d,e⟩ <;> exact ⟨h.atom_mem nx ax ux c a b d,h.atom_mem nx ax ux c a b e⟩
  · intro D E g P Q a b
    obtain ⟨⟨u,_⟩,v,_⟩ := (edge _ _).mp g
    exact (edge _ _).mpr ⟨h.neg_mem ux u a,h.neg_mem ux v b⟩
  · intro D E P Q g k B C a b
    obtain ⟨⟨u,d⟩,v,e⟩ := (edge _ _).mp g
    obtain ⟨⟨w,_⟩,s,_⟩ := (edge _ _).mp k
    exact (edge _ _).mpr ⟨h.meet_mem u d w a,h.meet_mem v e s b⟩
  intro i hi D E g B C a b
  obtain ⟨⟨u,d⟩,v,e⟩ := (edge _ _).mp g
  exact (edge _ _).mpr ⟨h.projection_mem nx ax ux c hi u d a,h.projection_mem nx ax ux c hi v e b⟩
end IU13B1.Neeman

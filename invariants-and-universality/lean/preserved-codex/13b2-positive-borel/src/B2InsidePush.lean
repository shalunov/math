import B2InsideGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem SharpActualInnerZF.pushGraph (h : SharpActualInnerZF V I) (u : I U) (xU : V.mem x U)
    (fg : I f) (mf : V.Map f V.omega U) (mg : V.Map G V.omega U)
    (l : sharpAssignmentPush V f G x) : I G := by
  have d : insideDef V I f (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨
      ∃ i, V.mem i (s 4) ∧ s 0 = V.succ i ∧ V.atPair (s 5) i (s 1)) := by
    repeat first | apply insideDef.either | apply insideDef.both | apply insideDef.someMem h | apply insideDef.eq | apply insideDef.pair h | apply insideDef.succ h
  obtain ⟨K,k,t⟩ := d.graph (s := push V.empty (push x (push V.omega (V.env f)))) h fg
    h.actual_omega.1 u (inner_push (inner_push (inner_push (fun _ => fg) h.actual_omega.1)
      (h.transitive _ _ u xU)) h.zero)
  change V.Rel V.omega U K (fun i y => (i = V.empty ∧ y = x) ∨
    ∃ j, V.mem j V.omega ∧ i = V.succ j ∧ V.atPair f j y) at t
  have eq : K = G := by
    apply V.laws.ext
    intro z
    constructor
    · intro w
      obtain ⟨i,y,m,n,rfl⟩ := t.1 _ w
      rcases (t.2 _ _ m n).mp w with ⟨rfl,rfl⟩|⟨j,jw,e,g⟩
      · exact l.1
      exact l.2 _ _ _ jw e g
    intro w
    obtain ⟨i,iw,rfl⟩ := mg.1 _ w
    apply (t.2 _ _ iw (mg.2 _ iw).1).mpr
    rcases Rise.omega_split iw with rfl|⟨j,jw,rfl⟩
    · exact .inl ⟨rfl,map_at mg l.1⟩
    have a := (mf.2 j jw).2
    exact .inr ⟨j,jw,rfl,(map_at mg (l.2 _ _ _ jw rfl a)).symm ▸ a⟩
  exact eq ▸ k

end IU13B2.Dyadic.InternalTree.Loom

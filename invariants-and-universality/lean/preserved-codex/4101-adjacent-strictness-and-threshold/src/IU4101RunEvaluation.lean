import IU4101Readout
import IU4101InternalReductionSoundness
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101CodedForce IU4101InternalCollapse
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O g : M.obj}
variable {s : Setting M} {π : PresentationIn s p b c T A₀ L O}
variable {W B Slots A d U P G X t F V' D R At J Z : (inner p).obj}

theorem Run.atoms
    (run : Run (inner p).omega π.H.a π.b₀ π.H.L W B Slots A U X t F V' D)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (lay : Layout (inner p).omega π.H.a π.b₀ π.H.L W)
    (r : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At J Z)
    (fil : DirectedFilter P G X) (pos : ∃ u, u ∈ X) :
    ∀ j, j ∈ (inner p).omega → (IU4102.row π.B j D ↔ ∃ u, u ∈ X ∧ IU4102.val At j u) := by
  have hx := (π.raw D).mpr run.raw
  have atom := run.raw_stable (inner_zf p) (innerOmega p) sys lay fil pos π.raw r.1
  have stab := stabilize_basis s π (R := R) hx pos (by
    intro q u qx ux
    obtain ⟨v,vx,vq,vu⟩ := fil.2 q u qx ux
    exact ⟨v,vx,((sys.collapse.2.2 v q).mp vq).2.2,((sys.collapse.2.2 v u).mp vu).2.2⟩)
    (fun q y _ h => ((r.1 q y).mp h).2.1)
    (fun q _ _ qx _ qu => r.restrict (fil.1 q qx) qu) (fun i k n m _ _ _ _ => atom i k n m)
  intro j jw
  constructor
  · intro dx
    obtain ⟨q,qx,h⟩ := stab j jw
    exact ⟨q,qx,(r.2.1 j q).mpr ⟨jw,fil.1 q qx,fun y qy => (h y qy).mp dx⟩⟩
  · rintro ⟨q,qx,v⟩
    exact ((r.2.1 j q).mp v).2.2 D ((r.1 q D).mpr
      (run.extends_point (inner_zf p) sys fil qx hx))

theorem Run.evaluate
    (run : Run (inner p).omega π.H.a π.b₀ π.H.L W B Slots A U X t F V' D)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (lay : Layout (inner p).omega π.H.a π.b₀ π.H.L W)
    (r : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At J Z)
    (fil : DirectedFilter P G X) (pos : ∃ u, u ∈ X) (hit : Hits X (Decision π.edges J Z)) :
    ∃ S, IU4101.Eval (inner p).omega π.B π.edges π.labels D S ∧
      ∀ n, n ∈ S ↔ n ∈ (inner p).omega ∧ ∃ q, q ∈ X ∧ IU4102.val Z n q :=
  reads_eval (inner_zf p) π.me π.ml sys.collapse.frame fil r.2.2.2 r.2.2.1
    (r.down sys) (run.atoms sys lay r fil pos) hit

theorem Readout.realizations
    (r : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At J Z)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (lay : Layout (inner p).omega π.H.a π.b₀ π.H.L W)
    {e : (inner p).obj} (idx : Index π.b₀ e) :
    ∀ q, q ∈ P → GroundRealization P G (inner p).omega π.X π.B π.edges π.labels Z q := by
  intro q qp
  obtain ⟨X,t,F,V',D,fil,qx,hit,run⟩ :=
    through (inner_zf p) (inner_choice p) (innerOmega p) lay idx sys qp
      (decisions (inner_zf p) sys.collapse.frame r.2.2.2)
  obtain ⟨S,ev,h⟩ := run.evaluate sys lay r fil ⟨q,qx⟩ hit
  exact ⟨X,D,S,fil,qx,(π.raw D).mpr run.raw,ev,h⟩

#print axioms Run.evaluate
#print axioms Readout.realizations
end IU4101Sync

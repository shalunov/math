import B2MoveAppearance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem move_rank_graph (o : V.Ordinal α) (lim : ¬∃ j, V.mem j α ∧ α = V.succ j)
    (h : relativeLast V (sharpMarkedDefBase V B) α X) :
    ∃ r, V.Map r X α ∧ ∀ b a, V.mem a X → V.mem b a → V.mem (V.app r b) (V.app r a) := by
  have tr := sharp_marked_stage_transitive o h
  obtain ⟨F,H,top⟩ := h
  have hist := H
  obtain ⟨_,_,_,_,row⟩ := H
  have cover (x) (u : V.mem x X) : ∃ i, V.mem i α ∧ moveAppearance V F x i := by
    obtain ⟨i,Y,m,e,w⟩ := ((row _ _ top).2 lim _).mp u
    exact ⟨i,m,Y,e,w⟩
  obtain ⟨r,d⟩ := V.relate X α (V.env F)
    (fun s => moveLeast V (s 2) (s 0) (s 1))
    (by unfold moveLeast moveAppearance; int16410)
  change V.Rel X α r (moveLeast V F) at d
  obtain ⟨t,z⟩ := d.map (by
    intro x u
    obtain ⟨i,⟨a,l⟩,b⟩ := moveLeast.exists o (cover x u)
    exact ⟨i,a,l,fun j p q => b j ⟨p,q⟩⟩)
  refine ⟨r,t,?_⟩
  intro b a m u
  have v := tr _ m _ u
  exact moveLeast.lower o hist (t.2 a m).1 (t.2 b v).1 (z _ m) (z _ v) u

theorem checked_in_initial {D : V.obj → Prop}
    (h : classElementary V.mem D (sharpLiteralConstructible V B)) (pc : D M.carrier)
    (g : Generic O S) (a : D x) : initialImage M g D (check M g x) := by
  let s := push x (V.env M.carrier)
  have c (n) : D (s n) := by cases n with | zero => exact a | succ => exact pc
  have sc (n) := h.1 _ (c n)
  obtain ⟨i,d,w⟩ := properLabel.exists (M := M) true (h.1 _ pc) (h.1 _ a)
  have body := (labelSlot.iff 0 true sc d).mpr w
  have v := (h.2 s c _).mpr ((sharp_sat_exist s _).mpr ⟨i,d,body⟩)
  obtain ⟨j,p,t⟩ := (sharp_sat_exist_class _ _ _ _).mp v
  have z := (h.2 (push j s) (by intro n; cases n with | zero => exact p | succ n => exact c n) _).mp t
  exact ⟨j,p,properLabel.val (M := M) g ((labelSlot.iff 0 true sc (h.1 _ p)).mp z)⟩

end IU13B2.Dyadic.InternalTree.Loom

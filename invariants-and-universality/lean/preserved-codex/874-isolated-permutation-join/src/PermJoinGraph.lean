import Link874
import PermJoinOrbit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {i j k : Γ → B.obj}

theorem atD (ff : V A i) (xx : V A j) (yy : V A k) :
    D A (fun t => B.atPair (i t) (j t) (k t)) := (xx.ord yy).mem ff

include z
/-- Replacement for unique, internally specified outputs. Only the unique
value, never an arbitrary witness of the defining relation, is picked. -/
theorem unique_graph {R : M.obj → M.obj → Prop}
    (dr : D (base (Link.carrier z)).up (fun t => R t.1 t.2))
    (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ R x y)
    (uniq : ∀ x, M.mem x X → ∀ y, M.mem y Y → R x y →
      ∀ w, M.mem w Y → R x w → w = y) :
    ∃ f, M.Map f X Y ∧ ∀ x, M.mem x X → R x (M.app f x) := by
  let B := Link.carrier z
  let u (x : M.obj) := pick M.empty (fun y => M.mem y Y ∧ R x y)
  have du : V (base B) u :=
    V.pick (A:=base B) (r:=fun x y => M.mem y Y ∧ R x y) (V.const _)
      (((V.last _).mem (V.const _)).and dr)
  have ok (x) (hx : M.mem x X) : M.mem (u x) Y ∧ R x (u x) := by
    obtain ⟨y,hy,h⟩ := total _ hx
    have e : u x = y := pick_spec ⟨hy,h⟩ (fun w t => uniq x hx y hy h w t.1 t.2)
    rw [e]
    exact ⟨hy,h⟩
  obtain ⟨f,hf⟩ := IU823FO.replace (M:=B) X ((V.root B).ord du)
  have a (x) (hx : M.mem x X) : M.app f x = u x := by
    apply z.application _ _ _ ((hf _).mpr ⟨x,hx,rfl⟩)
    intro y h
    obtain ⟨i,_,e⟩ := (hf _).mp h
    obtain ⟨rfl,w⟩ := z.orderedEq e
    exact w
  refine ⟨f,⟨?_,?_⟩,fun x m => (a x m).symm ▸ (ok _ m).2⟩
  · intro p m
    obtain ⟨x,hx,e⟩ := (hf _).mp m
    exact ⟨x,hx,by rw [a x hx]; exact e⟩
  · intro x m
    rw [a x m]
    exact ⟨(ok _ m).1,(hf _).mpr ⟨_,m,rfl⟩⟩

theorem internal_induction {P : M.obj → Prop} (hi : KF M I)
    (dp : D (base (Link.carrier z)) P) (e : P M.empty)
    (s : ∀ A x B, M.sub A I → P A → M.mem x I → ¬ M.mem x A → Build M A x B → P B) :
    P I := by
  obtain ⟨D,h⟩ := IU823FO.sep (M:=Link.carrier z) (M.power I) dp
  exact z.k_induction hi ⟨D,fun a => (h a).trans (and_congr (z.power_spec _ _) Iff.rfl)⟩
    e s (fun _ t => t)

end IU874.PermJoin

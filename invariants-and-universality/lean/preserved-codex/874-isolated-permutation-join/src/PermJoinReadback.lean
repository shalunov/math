import PermJoinPieces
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
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v : Γ → B.obj}
variable {N N' q' y' r' : M.obj}

/-- The possible projected F-orbits of a set of labelings. -/
def Project (M : Sets.{u}) (L N q : M.obj) : Prop :=
  ∃ y r, M.mem y N ∧ M.mem r q ∧ Copies M L y r

theorem dProject (L : B.obj) (dn : V A u) (dq : V A v) :
    D A (fun a => Project B.toSets L (u a) (v a)) := by
  unfold Project
  apply D.ex
  apply D.ex
  exact ((V.last _).up.mem dn.up.up).and (((V.last _).mem dq.up.up).and
    (dCopies L (V.last _).up (V.last _)))

include z
/-- Actual internal specification with a default when no unique value exists. -/
theorem default_graph {rel : M.obj → M.obj → Prop} (e : M.mem E Y)
    (drel : D (base (Link.carrier z)).up (fun t => rel t.1 t.2)) (X : M.obj) :
    ∃ f, M.Map f X Y ∧ ∀ x, M.mem x X → ∀ y, M.mem y Y → rel x y →
      (∀ w, M.mem w Y → rel x w → w = y) → M.app f x = y := by
  let B := Link.carrier z
  let u (x) := pick E (fun y => M.mem y Y ∧ rel x y)
  have du : V (base B) u :=
    V.pick (A:=base B) (r:=fun x y => M.mem y Y ∧ rel x y) (V.const _)
      (((V.last _).mem (V.const _)).and drel)
  have h (x) : M.mem (u x) Y := by
    rcases (pick_iff E (fun y => M.mem y Y ∧ rel x y) (u x)).mp rfl with k|k
    · exact k.1.1
    · exact k.1.symm ▸ e
  obtain ⟨f,hf,w⟩ := unique_graph z (X:=X) (R:=fun x y => y = u x)
    ((V.last _).eq du.up) (fun x _ => ⟨_,h x,rfl⟩) (fun _ _ _ _ g _ _ p => p.trans g.symm)
  refine ⟨f,hf,fun x m y n a b => (w x m).trans ?_⟩
  exact pick_spec ⟨n,a⟩ (fun i k => b i k.1 k.2)

theorem projection_exists (lj : M.sub L J) (ha : action M C J b H)
    (hk : M.sub K J) (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (ind : Induced M H K L F) (hq : Quotient M C L F Q)
    (hy : tuple M C J y) (yn : M.mem y N) : ∃ q, M.mem q Q ∧ Project M L N q := by
  obtain ⟨_,_,_,af⟩ := z.induced_action ha hk hl ind
  obtain ⟨r,hr,e⟩ := z.restrict_tuple hy lj
  obtain ⟨q,oq⟩ := z.orbit_exists af hr
  exact ⟨q,(hq q).mpr ⟨r,hr,oq⟩,y,r,yn,ZF.orbit_self af hr oq,
    (copies_iff z lj hy.1 hr.1).mpr (fun j m => (e _ m).symm)⟩

/-- One graph on the full power set of output tuples in a fixed orbit. The inputs
may use different normalizing witnesses, but must have the same marked table. -/
theorem residual_projection (hj : KF M J) (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (sur : M.Onto δ U K)
    (ha : action M C J b H) (ind : Induced M H K L F)
    (hy : Quotient M C J H Y) (ho : M.mem o Y) (hq : Quotient M C L F Q) :
    ∃ f, M.Map f (M.power o) Q ∧ ∀ N, M.sub N o → (∃ y, M.mem y N) →
      ∀ x, (∀ y, M.mem y N → Pattern M I J U δ x y) →
      ∀ q, M.mem q Q → (M.app f N = q ↔ Project M L N q) := by
  have lj : M.sub L J := fun _ m => ((hl _).mp m).1
  have ex (u v) (h : M.mem u o) (a : M.mem u v) :=
    projection_exists z lj ha hk hl ind hq (orbit_tuple hy ho h) a
  obtain ⟨y,yo⟩ := has_rep ha hy ho
  obtain ⟨e,he,_⟩ := ex y o yo yo
  obtain ⟨f,hf,v⟩ := default_graph z he (rel:=Project M L)
    (dProject L (V.root (Link.carrier z)).up (V.last _)) (M.power o)
  refine ⟨f,hf,?_⟩
  rintro N ns ⟨t,tm⟩ x pat
  obtain ⟨p,hp,pr⟩ := ex _ _ (ns _ tm) tm
  have single (q) (m : M.mem q Q) (k : Project M L N q) : q = p := by
    obtain ⟨y₁,r₁,s₁,w₁,c₁⟩ := k
    obtain ⟨y₂,r₂,s₂,w₂,c₂⟩ := pr
    have a₁ := (copies_iff z lj (orbit_tuple hy ho (ns _ s₁)).1 (orbit_tuple hq m w₁).1).mp c₁
    have a₂ := (copies_iff z lj (orbit_tuple hy ho (ns _ s₂)).1 (orbit_tuple hq hp w₂).1).mp c₂
    exact normalized_residual z hj hu hk hl sur ha ind hy ho hq m hp
      (ns _ s₁) (ns _ s₂) (pat _ s₁) (pat _ s₂) w₁ w₂
      (fun j a => (a₁ j a).symm) (fun j a => (a₂ j a).symm)
  intro q m
  rw [v _ ((z.power_spec _ _).mpr ns) p hp pr single]
  exact ⟨fun e' => e' ▸ pr,fun u => (single _ m u).symm⟩
end IU874.PermJoin

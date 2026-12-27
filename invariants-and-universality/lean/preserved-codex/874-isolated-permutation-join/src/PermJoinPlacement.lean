import PermJoinComparison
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
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u : Γ → B.obj}
variable {T V₀ Z' D₀ s bL : M.obj}

def AllPlacements (M : Sets.{u}) (L Q D₀ o : M.obj) :=
  ∀ y, M.mem y o → ∀ q, M.mem q Q → ∀ r, M.mem r q → Copies M L y r → M.mem q D₀

theorem dPlacements (L Q D₀ : B.obj) (du : V A u) :
    D A (fun t => AllPlacements B.toSets L Q D₀ (u t)) := by
  unfold AllPlacements
  apply D.all
  refine ((V.last _).mem du.up).imp ?_
  apply D.all
  refine ((V.last _).mem (V.const Q)).imp ?_
  apply D.all
  exact ((V.last _).mem (V.last _).up).imp
    ((dCopies L (V.last _).up.up (V.last _)).imp ((V.last _).up.mem (V.const D₀)))

include z
theorem placement_set (L Q D₀ Y : M.obj) :
    ∃ B, ∀ o, M.mem o B ↔ M.mem o Y ∧ AllPlacements M L Q D₀ o :=
  IU823FO.sep (M:=Link.carrier z) Y (dPlacements L Q D₀ (V.root (Link.carrier z)))

/-- If a fixed pattern fails to yield the old RK reduction, then either the
rows lack a mode or a specific full old event fails the finite placement test.
All involved sets are internal and the failure uses the printed completion. -/
theorem residual_obstruction (cr : CodesRed M C Z') (hj : finite M J)
    (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hd : M.Map δ U K) (sur : M.Onto δ U K)
    (ha : action M C J b H) (ind : Induced M H K L F)
    (ord : Ordered M C d I a X P) (hv : uf M S V₀)
    (hy : law M C d J b H Y W) (hq : law M C d L bL F Q R)
    (ht : product M S X T) (hf : M.Map f T Y)
    (push' : ∀ B, M.sub B Y → (M.mem B W ↔
      Large M S V₀ (fun s => Large M X P (fun x => M.mem (M.app f (M.ordered s x)) B))))
    (fail : ¬ rk M Q R S V₀) :
    (¬ Large M S V₀ (fun s => ∃ q, M.mem q Q ∧ Mode M I J U δ L X P f s q)) ∨
      ∃ D₀ B, M.sub D₀ Q ∧ FullImage M C d L bL D₀ ∧
        (∀ o, M.mem o B ↔ M.mem o Y ∧ AllPlacements M L Q D₀ o) ∧ ¬ FullImage M C d J b B := by
  apply Classical.or_iff_not_imp_left.mpr
  intro n
  have mode := Classical.not_not.mp n
  obtain ⟨k,km,get⟩ := mode_graph z cr (z.kfinite hj) hu hk hl hd sur ha ind
    (fun x m => (ord.1 _).mp m) ord.2.1 hy.1 hq.1 hq.2.1 ht hf
  obtain ⟨D₁,hD⟩ := z.image_exists km V₀
  have uf' := z.image_uf hv km hD
  apply Classical.byContradiction
  intro no
  apply fail
  apply (z.rk_image hq.2.1).mpr
  refine ⟨k,km,?_⟩
  have eq : R = D₁ := by
    apply uf_equal z hq.2.1 uf'
    intro A sa a'
    obtain ⟨B,p⟩ := placement_set z L Q A Y
    have sy : M.sub B Y := fun _ m => ((p _).mp m).1
    have good : M.mem B W := by
      apply ((ZF.law_iff.mp hy).2.2 _ sy).mpr
      exact Classical.byContradiction fun bad =>
        no ⟨A,B,sa,((ZF.law_iff.mp hq).2.2 _ sa).mp a',p,bad⟩
    obtain ⟨D₂,w,e⟩ := ZF.large_and hv mode ((push' _ sy).mp good)
    obtain ⟨D₃,sub,r⟩ := z.preimage km A
    have inc : M.sub D₂ D₃ := by
      intro s sm
      have ms := z.powerset_uf hv w _ sm
      obtain ⟨⟨q,m,u⟩,a₀⟩ := (e s ms).mp sm
      obtain ⟨_,_,⟨y,t,oy,qt,_,c⟩,t'⟩ := z.large_point ord.2.1 (ZF.large_and ord.2.1 u a₀)
      apply (r s ms).mpr
      rw [get _ ms _ m u]
      exact ((p _).mp t').2 y oy q m t qt c
    exact (hD A).mpr ⟨sa,D₃,hv.2.2.2.1 _ _ inc sub w,r⟩
  rw [eq]
  exact hD

end IU874.PermJoin

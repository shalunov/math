import IU881Capture
/-! Reflect the parameter and common-lower-degree tests through the
actual reducing graph. The target receives precisely the tests that
hold in the source, with Martin still on the outside. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}
variable {I J a b σ F c d j₀ i₀ j₁ : M.obj}


def realizes (M : Model.{u}) (I a J b F : M.obj) :=
  ∀ B, M.sub B (source M J) →
    (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) F B) (outer M I a))

theorem through_target {p : M.obj → Prop} (hf : Maps M (source M I) (source M J) F)
    (law : realizes M I a J b F) (defn : D (base M) (fun w => p (second M w)))
    (u : cones M fun d => Fair M fun z => p (second M (output M I a F d z))) :
    Fair M fun z => p (vector M J b z) := by
  let B := cut M (source M J) fun w => p (second M w)
  have spec (w) : M.mem w B ↔ M.mem w (source M J) ∧ p (second M w) := by
    exact mem_cut _ defn _
  have h := (law B (fun _ h => ((spec _).mp h).1)).mpr
  obtain ⟨x,hx⟩ := u
  have src := h ((mem_outer _ _ _).mpr ⟨pull_sub _ _ _,x,fun y hy =>
    (hx y hy).mono fun z e => (mem_pull _ _ _ _).mpr
      ⟨in_cross (in_degrees _) (vector_in _ _ _),
        (spec _).mpr ⟨hf.2 _ (in_cross (in_degrees _) (vector_in _ _ _)),e⟩⟩⟩)
  obtain ⟨t,ht⟩ := ((mem_outer _ _ _).mp src).2
  apply (ht t (TLe.refl t)).mono; intro z e
  have hz := ((spec _).mp e).2
  rwa [snd_pair] at hz

def parameter (M : Model.{u}) (a i : M.obj) := view M (read M a i)

theorem parameter_test (hf : Maps M (source M I) (source M J) F)
    (law : realizes M I a J b F) (h : captures M I a F j₀ i₀) (hj : M.mem j₀ J) :
    Fair M fun z => TLe (parameter M a i₀)
      (join (parameter M b j₀) (row M z (asN M j₀))) := by
  let p := fun v => below M (degree (parameter M a i₀)) (read M v j₀)
  have d : D (base M) (fun w => p (second M w)) := belowD (V.const _) ((secondV (V.root M)).rd (V.const _))
  obtain ⟨hi,x,hx⟩ := h
  have u : cones M fun t => Fair M fun z => p (second M (output M I a F t z)) := by
    refine ⟨x,fun y hy => (hx y hy).mono (fun z e => ?_)⟩
    rw [vector_get _ _ hi] at e
    exact below_trans ((below_deg _ _).mpr (join_l _ _)) e
  apply (through_target (p:=p) hf law d u).mono
  intro z t
  unfold p at t
  rwa [vector_get _ _ hj,below_deg] at t

theorem avoids_on_row (r : Real M) (i : N M) :
    Fair M fun z => ¬ TLe (row M z i) r := by
  let g := fun n => (downReal M r (asN M n)).v
  have v : V (base M) g := (downV (RV.const r) (Num.norm (V.root M))).v
  apply (Slots.avoid_list (graphOn M M.omega g) i).mono
  intro z hz e
  obtain ⟨n,w⟩ := down_surj e
  apply hz n
  rw [rd_graph v n.ok]
  unfold g; rw [asN_v,w]

def extra (M : Model.{u}) (c p q : M.obj) :=
  ∃ d, below M d p ∧ below M d q ∧ ¬ below M d c

theorem shared_test (hf : Maps M (source M I) (source M J) F)
    (law : realizes M I a J b F)
    (u : captures M I a F j₀ i₀) (v : captures M I a F j₁ i₀)
    (hj : M.mem j₀ J) (hk : M.mem j₁ J) (r : Real M) :
    Fair M fun z => extra M (degree r)
      (degree (join (parameter M b j₀) (row M z (asN M j₀))))
      (degree (join (parameter M b j₁) (row M z (asN M j₁)))) := by
  let p := fun w => extra M (degree r) (read M w j₀) (read M w j₁)
  have d : D (base M) (fun w => p (second M w)) := by
    unfold p extra; repeat' first | with_reducible apply belowD | with_reducible apply secondV | fs881
  have t : cones M fun e => Fair M fun z => p (second M (output M I a F e z)) := by
    obtain ⟨x,hx⟩ := cones_inter u.2 v.2
    refine ⟨x,fun y hy => ?_⟩
    obtain ⟨j,k⟩ := hx _ hy
    apply ((j.inter k).inter (avoids_on_row r (asN M i₀))).mono
    intro z hz
    refine ⟨_,hz.1.1,hz.1.2,fun he => hz.2 ?_⟩
    rw [vector_get _ _ u.1,below_deg] at he
    exact (join_r _ _).trans he
  apply (through_target (p:=p) hf law d t).mono
  intro z h
  unfold p at h
  rwa [vector_get _ _ hj,vector_get _ _ hk] at h
end IU881.Shift

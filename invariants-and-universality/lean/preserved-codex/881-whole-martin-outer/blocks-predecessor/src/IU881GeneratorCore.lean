import IU881TagSeries
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def conullAt (d : HistoryData M) (P : Real M → Prop) :=
  ∃ U, fullEvent M d.μ U ∧ ∀ x : Real M, M.mem x.v U → P x

variable {P₁ P₂ : Real M → Prop}

theorem conullAnd (h : conullAt d P₁) (g : conullAt d P₂) :
    conullAt d (fun x => P₁ x ∧ P₂ x) := by
  obtain ⟨U,e,t⟩ := h
  obtain ⟨V,f,p⟩ := g
  exact ⟨TapeMeet M U V,full_meet_event d.m e f,
    fun x u => ⟨t x ((tapeMeet_spec _ _ _).mp u).1,p x ((tapeMeet_spec _ _ _).mp u).2⟩⟩

theorem conullOf (u : ∀ x, P₁ x) : conullAt d P₁ :=
  ⟨IU882.C M,⟨(actualBorel_sigma _).2.1,d.m.1.2.2.1⟩,fun x _ => u x⟩

theorem finiteConull (m : Nat) (P : (i : N M) → i < width M m → Real M → Prop)
    (g : ∀ i h, conullAt d (P i h)) : conullAt d (fun x => ∀ i h, P i h x) := by
  induction m with
  | zero => exact conullOf d (fun _ i h => (lt0 i h).elim)
  | succ m ih =>
    obtain ⟨U,f,w⟩ := conullAnd d (ih (fun i h => P i (trans h (next _)))
      (fun i _ => g i _)) (g (width M m) (next _))
    refine ⟨U,f,fun x t i h => ?_⟩
    rcases ltS.mp h with rfl|v
    · exact (w x t).2
    exact (w x t).1 i v

theorem signConull (P : (t : N M) → t = 0 ∨ t = 1 → Real M → Prop)
    (g : ∀ t h, conullAt d (P t h)) : conullAt d (fun x => ∀ t h, P t h x) := by
  obtain ⟨U,f,p⟩ := conullAnd d (g 0 (.inl rfl)) (g 1 (.inr rfl))
  refine ⟨U,f,fun x u t h => ?_⟩
  rcases h with rfl|rfl
  · exact (p x u).1
  exact (p x u).2

def goodMotion (T₁ : Motion l m) (x : Real M) :=
  M.mem x.v (commonSet d T₁) ∧ CutSummable M (loss d T₁ x) ∧
    ∀ v u, transports T₁ v u → CutSummable M (tagLoss d T₁ v u x)

theorem motion_conull (ad : AD M) (T₁ : Motion l m) (e : eligible d T₁) :
    conullAt d (goodMotion d T₁) :=
  ⟨commonSet d T₁,common_full d T₁ ad e,fun x t => ⟨t,motion_series d T₁ ad e x t,
    fun _ _ g => tag_series d T₁ ad e g x t⟩⟩

def allMotions (l : N M) {m : Nat} (z : 0 < width M m) (x : Real M) :=
  (∀ n : N M, n < l → goodMotion d (prefixFlip l n z) x) ∧
  (∀ (r : N M), r < width M m → ∀ (t : N M) (v : t = 0 ∨ t = 1),
    goodMotion d (translation l (plus l r) z v) x) ∧
  ∀ (r : N M) (p : r < width M m) (s : N M) (q : s < width M m) (e : r ≠ s)
    (t : N M) (v : t = 0 ∨ t = 1), goodMotion d (signedShear (offsets l p q e) v) x

theorem generator_core (ad : AD M) (b : Nat) (z : 0 < width M m) :
    conullAt d (allMotions d (width M b) z) := by
  unfold allMotions
  apply conullAnd d
  · apply finiteConull d b
    exact fun n _ => motion_conull d ad _ (eligible_prefix d _ n z)
  apply conullAnd d
  · apply finiteConull d m
    intro r _
    apply signConull d
    exact fun _ v => motion_conull d ad _ (eligible_translation d ad _ _ z v)
  apply finiteConull d m
  intro r p
  apply finiteConull d m
  intro s q
  by_cases e : r ≠ s
  · obtain ⟨U,g,y⟩ := signConull d (fun _ v =>
      goodMotion d (signedShear (offsets (width M b) p q e) v))
      (fun _ v => motion_conull d ad _ (eligible_shear d _ v))
    exact ⟨U,g,fun x u _ => y x u⟩
  exact conullOf d (fun _ h => (e h).elim)

theorem positiveWidth (M : Model.{u}) (m : Nat) : 0 < width M (m+1) := ltS.mpr (zle _)

theorem three_systems (ad : AD M) :
    conullAt d (fun x => allMotions d 0 (positiveWidth M 1) x ∧
      allMotions d 0 (positiveWidth M 3) x ∧ allMotions d (width M 2) (positiveWidth M 3) x) :=
  conullAnd d (generator_core d ad 0 _) (conullAnd d (generator_core d ad 0 _) (generator_core d ad 2 _))

end IU881.Freeze.Block

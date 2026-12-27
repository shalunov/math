import I8111Foundation

/-! Internal cumulative hierarchy by ZF Replacement, without outside transfinite recursion. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Internal
universe u
variable {M : Model.{u}}
open Classical
open Reach (ordinalD succ_ord succ_mem below cmp zero_ord)
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R : M.obj → M.obj → Prop} {φ : M.obj → M.obj}
variable {δ ε : M.obj}


def layer (M : Model.{u}) (G δ : M.obj) :=
  M.sUnion (image M δ (fun x => M.power (read M G x)))

theorem layerD (a : V C u) (b : V C v) : V C (fun i => layer M (u i) (v i)) :=
  (imageD (F:=fun i x => M.power (read M (u i) x)) b (powD (a.up.rd (V.last _)))).su

theorem layer_iff (M : Model.{u}) (G δ x : M.obj) :
    M.mem x (layer M G δ) ↔ ∃ ε, M.mem ε δ ∧ M.sub x (read M G ε) := by
  rw [layer,M.union_spec]
  constructor
  · rintro ⟨v,t,b⟩
    obtain ⟨z,u,rfl⟩ := (image_iff δ (powD ((V.const G).rd (V.root M))) _).mp t
    exact ⟨_,u,(M.power_spec _ _).mp b⟩
  rintro ⟨z,t,h⟩
  exact ⟨_,(image_iff δ (powD ((V.const G).rd (V.root M))) _).mpr ⟨z,t,rfl⟩,(M.power_spec _ _).mpr h⟩

def Builds (M : Model.{u}) (G δ : M.obj) := ∀ ε, M.mem ε δ → read M G ε = layer M G ε

def cumulative (M : Model.{u}) (δ : M.obj) :=
  pick M.empty (fun x => ∃ G, Builds M G δ ∧ x = layer M G δ)

theorem buildsD (a : V C u) (b : V C v) : D C (fun i => Builds M (u i) (v i)) := by
  apply D.all
  let x := V.last C
  exact (x.mem b.up).imp ((a.up.rd x).eq (layerD a.up x))

theorem cumulativeD (a : V C u) : V C (fun i => cumulative M (u i)) := by
  apply V.pick (r:=fun i x => ∃ G, Builds M G (u i) ∧ x = layer M G (u i)) (V.const _)
  apply D.ex
  exact (buildsD (V.last _) a.up.up).and ((V.last C).up.eq (layerD (V.last _) a.up.up))

theorem layer_same (e : ∀ y, M.mem y δ → read M G y = read M H y) :
    layer M G δ = layer M H δ := by
  apply M.ext
  intro z
  rw [layer_iff,layer_iff]
  exact exists_congr fun y => and_congr_right fun h => by rw [e _ h]

theorem Builds.value (v : Builds M G δ) (o : M.Ordinal δ) :
    cumulative M δ = layer M G δ := by
  apply pick_spec (p:=fun x => ∃ H, Builds M H δ ∧ x = layer M H δ) ⟨G,v,rfl⟩
  rintro _ ⟨H,h,rfl⟩
  apply layer_same
  have d := ((V.const H).rd (V.root M)).eq ((V.const G).rd (V.root M))
  apply induction (((V.root M).mem (V.const δ)).imp d)
  intro x ih r
  rw [v _ r,h _ r]
  exact layer_same (fun y t => ih _ t (o.1 _ r _ t))

theorem Builds.entry (v : Builds M G δ) (o : M.Ordinal δ) (t : M.mem ε δ) :
    read M G ε = cumulative M ε := by
  have b : Builds M G ε := fun _ j => v _ (o.1 _ t _ j)
  exact (v _ t).trans (b.value (below o t)).symm

theorem builds_exists (o : M.Ordinal δ) : ∃ G, Builds M G δ := by
  apply ord_ind (P:=fun δ => ∃ G, Builds M G δ) _ _ o
  · apply D.ex; exact buildsD (V.last _) (V.root M).up
  intro a b ih
  let H := draw M a (cumulative M)
  have e : Exact M a (cumulative M) H := draw_spec _ (cumulativeD (V.root M))
  refine ⟨H,fun y t => ?_⟩
  obtain ⟨G,w⟩ := ih y t
  rw [e.get t,w.value (below b t)]
  exact layer_same fun z r => (w.entry (below b t) r).trans (e.get (b.1 _ t _ r)).symm

theorem cumulative_iff (o : M.Ordinal δ) (x : M.obj) :
    M.mem x (cumulative M δ) ↔ ∃ ε, M.mem ε δ ∧ M.sub x (cumulative M ε) := by
  obtain ⟨G,t⟩ := builds_exists o
  rw [t.value o,layer_iff]
  exact exists_congr fun y => and_congr_right fun h => by rw [t.entry o h]

theorem cumulative_mono (o : M.Ordinal δ) (e : M.mem ε δ) :
    M.sub (cumulative M ε) (cumulative M δ) := by
  intro x v
  obtain ⟨z,u,t⟩ := (cumulative_iff (below o e) _).mp v
  exact (cumulative_iff o x).mpr ⟨z,o.1 _ e _ u,t⟩

end IU8111DC.TreeGame.Challenge.Internal

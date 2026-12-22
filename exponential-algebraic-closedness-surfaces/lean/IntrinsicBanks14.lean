module
public import UniformPlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 Tame14 Trace14 SurfaceCount SurfaceSigns Product14
variable {p n N r K B : ℕ} {b : Bool}
def ExactGuard (W : Set (Space p → Space n)) (r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space p → Space n, (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z∈X, ∃i, g i∈W ∧ (∀u,cube u → g i u ∈ X) ∧ ∃u, cube u ∧ g i u = z

def ExactBank {A : Type} (b : Bool) (p r : ℕ) (P : A → Prop) (F : A → Set (Space n)) :=
  ∃ W : Set (Space p → Space n), Catalogue b W ∧ ∃ K B : ℕ, ∀ x, P x → ExactGuard W r K B (F x)

theorem ExactGuard.raise {M : Set (Space p → Space n)} {h k K r : ℕ} {S : Set (Space n)}
    (g : ExactGuard M r K h S) (bound : h≤k) : ExactGuard M r K k S := by
  obtain ⟨f,hf,hit⟩ := g
  exact ⟨f,fun i j => (hf i j).mono bound,hit⟩
theorem gather_exact {J : Type} [Fintype J] {p n r B : ℕ} {num : J → ℕ}
    (S : J → Set (Space n)) (W : J → Set (Space p → Space n)) {X : Set (Space n)}
    (h : ∀ i, ExactGuard (W i) r (num i) B (S i)) (hsub : ∀ i, S i ⊆ X)
    (hc : ∀ z ∈ X, ∃ i, z ∈ S i) :
    ExactGuard {g | ∃ j, g ∈ W j} r (Fintype.card (Σ i, Fin (num i))) B X := by
  classical
  choose f hg he using h
  let e := Fintype.equivFin (Σ i, Fin (num i))
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2,fun i => hg _ _,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hc _ hz
  obtain ⟨k,hw,hin,t,ht,et⟩ := he i _ hi
  have hfun := congrArg (fun w : Σ i, Fin (num i) => f w.1 w.2) (e.symm_apply_apply ⟨i,k⟩)
  refine ⟨e ⟨i,k⟩,⟨i,?_⟩,?_,t,ht,?_⟩
  · change f (e.symm (e ⟨i,k⟩)).1 (e.symm (e ⟨i,k⟩)).2 ∈ W i
    rw [hfun]; exact hw
  · intro u hu
    change f (e.symm (e ⟨i,k⟩)).1 (e.symm (e ⟨i,k⟩)).2 u ∈ X
    rw [hfun]; exact hsub i (hin _ hu)
  exact (congrFun hfun t).trans et
theorem exact_join {A J : Type} [Fintype J] {P : A → Prop} {S : J → A → Set (Space n)} {T : A → Set (Space n)}
    (h : ∀i, ExactBank b p r P (S i)) (sub : ∀x, P x → ∀i, S i x ⊆ T x)
    (hit : ∀x, P x → ∀z∈T x, ∃i, z∈S i x) : ExactBank b p r P T := by
  classical
  choose W hw k a H using h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range a
  exact ⟨_,finite_union W hw,_,B,fun x hx => gather_exact (num := k) (fun i => S i x) W
    (fun i => (H i x hx).raise (hB (mem_range_self i))) (sub x hx) (hit x hx)⟩

def padBank (D : Bank b p n) : Bank b (p+1) n where
  Param := D.Param
  finite := D.finite
  eval q v := D.eval q (Fin.tail v)
  form j := fun hx hv hy => D.form j hx (fun i => hv i.succ) hy

def pads (M : Set (Space p → Space n)) := {g : Space (p+1) → Space n | ∃f∈M, g = f ∘ Fin.tail}
theorem pad_catalogue {M : Set (Space p → Space n)} (h : Catalogue b M) : Catalogue b (pads M) := by
  obtain ⟨K,D,H⟩ := h
  refine ⟨K,fun i => padBank (D i),?_⟩
  rintro g ⟨f,hf,rfl⟩
  obtain ⟨i,q,he⟩ := H _ hf
  exact ⟨i,q,funext fun v => congrFun he (Fin.tail v)⟩

theorem pad_guard {M : Set (Space p → Space n)} {S : Set (Space n)} (h : ExactGuard M r K B S) :
    ExactGuard (pads M) r K B S := by
  obtain ⟨g,hg,H⟩ := h
  refine ⟨fun i => g i ∘ Fin.tail,fun i j => pad_jet (hg i j),?_⟩
  intro z hz
  obtain ⟨i,hi,sub,u,hu,he⟩ := H _ hz
  refine ⟨i,⟨g i,hi,rfl⟩,fun v hv => sub _ (fun j => hv j.succ),Local.put (1/2) u,?_,he⟩
  intro j;cases j using Fin.cases with
  | zero => change 0 < (1:ℝ)/2 ∧ (1:ℝ)/2<1;norm_num
  | succ j => exact hu j

theorem ExactBank.pad {A : Type} {P : A → Prop} {S : A → Set (Space n)} (h : ExactBank b p r P S) :
    ExactBank b (p+1) r P S := by
  obtain ⟨M,hM,K,B,H⟩ := h
  exact ⟨_,pad_catalogue hM,K,B,fun x hx => pad_guard (H x hx)⟩

theorem ExactBank.guard {A : Type} {P Q : A → Prop} {S : A → Set (Space n)} (h : ExactBank b p r P S)
    (hQ : ∀x,Q x → P x) : ExactBank b p r Q S := by
  obtain ⟨M,hM,K,B,H⟩ := h
  exact ⟨M,hM,K,B,fun x hx => H x (hQ x hx)⟩

def NamedOpen (b : Bool) (p n N r : ℕ) :=
  ∀ {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space p)} {f : (I → ℝ) → Space p → Space n},
    Format b F → enc b f → ExactBank b p r
      (fun x => boxed (F x) (f x) ∧ IsOpen (F x) ∧ ∀z∈F x, ContDiffAt ℝ N (f x) z ∧
        ∀ j i, |SurfaceSigns.part (fun w => f x w j) z i| ≤ 1) (fun x => f x '' F x)

def NamedImages (b : Bool) (p n r : ℕ) :=
  ∀ {I : Type} [Fintype I] {m : ℕ} {F : (I → ℝ) → Set (Space m)} {f : (I → ℝ) → Space m → Space n},
    Format b F → enc b f → ExactBank b p r (fun x => DimLE p (F x) ∧ boxed (F x) (f x)) (fun x => f x '' F x)
end EAC.ResultI.Count.HP.Uniform.Minor14
end

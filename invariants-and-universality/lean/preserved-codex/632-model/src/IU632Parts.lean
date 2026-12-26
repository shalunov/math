import IU632Remove
import IU632Full
import IU632High
import IU632Rank

/-! The quotient part of a full subfamily and the ordinal exceptional set. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical
def rowValue (M : Model.{u}) (κ z : M.obj) :=
  if ∃ α, M.mem α κ ∧ z = rightTag M α then project M κ z else κ

theorem v_rowValue {Γ : Type u} {A : Ctx M Γ} {z : Γ → M.obj} (κ : M.obj) (h : V A z) :
    V A (fun t => rowValue M κ (z t)) := by
  apply V.ite _ (v_project κ h) (V.const _)
  unfold rightTag
  fo

theorem rowValue_right {κ α : M.obj} (h : M.mem α κ) :
    rowValue M κ (rightTag M α) = α := by
  have e : ∃ β, M.mem β κ ∧ rightTag M α = rightTag M β := ⟨α,h,rfl⟩
  rw [rowValue,ite_eq_left e,project_right h]

theorem rowValue_mem (M : Model.{u}) (κ z : M.obj) :
    M.mem (rowValue M κ z) (M.succ κ) := by
  by_cases u : ∃ α, M.mem α κ ∧ z = rightTag M α
  · obtain ⟨a,ha,rfl⟩ := u
    rw [rowValue_right ha]
    exact (mem_succ _ _ _).mpr (.inl ha)
  rw [rowValue,ite_eq_right u]
  exact (mem_succ _ _ _).mpr (.inr rfl)

theorem rowValue_const (ad : AD M) {κ g : M.obj} (hk : M.Ordinal κ) :
    ∃ R, full M.mem R (quot M) ∧ ∃ β, ∀ x, M.mem x R →
      rowValue M κ (read M g (leftTag M x)) = β := by
  let f := fun a => rowValue M κ (read M g (leftTag M a))
  have h : RowTest M (fun x _ y _ => M.mem (f x) (f y)) := by
    intro Γ A x b y d hx _ hy _
    exact (v_rowValue κ ((V.const _).rd ((V.const _).ord hx))).mem
      (v_rowValue κ ((V.const _).rd ((V.const _).ord hy)))
  obtain ⟨R,u,v,hR,_,_,swap⟩ := row_swap (T:=fun x _ y _ => M.mem (f x) (f y)) ad @h
  refine ⟨R,hR,f u,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := full_other hR x
  have k := swap x y hx hy e
  rcases (ordinal_succ hk).2.2 (f x) (f u) (rowValue_mem M _ _) (rowValue_mem M _ _) with r|r|r
  · exact r
  · exact (no_cycle r (k.mp r)).elim
  · exact (no_cycle r (k.mpr r)).elim

theorem full_injection {S T : M.obj} (h : full M.mem T S) :
    ∃ g, (∀ x, M.mem x S → M.mem (read M g x) T) ∧
      ∀ x y, M.mem x S → M.mem y S → read M g x = read M g y → x = y := by
  obtain ⟨_,g,hg,k⟩ := h
  have a x (hx : M.mem x S) : M.mem (read M g x) T ∧ app M.mem g x (read M g x) := by
    obtain ⟨z,⟨hz,e⟩,_⟩ := hg.2 x hx
    rw [read_spec hg e]
    exact ⟨hz,e⟩
  refine ⟨g,fun x hx => (a x hx).1,?_⟩
  intro x y hx hy e
  exact (k _ (a y hy).1).unique ⟨hx,e ▸ (a x hx).2⟩ ⟨hy,(a y hy).2⟩

theorem full_left (ad : AD M) {κ S A : M.obj} (hk : M.Ordinal κ)
    (hs : full M.mem S (sumSet M κ))
    (ha : ∀ x, M.mem x A ↔ M.mem x (quot M) ∧ M.mem (leftTag M x) S) :
    full M.mem A (quot M) := by
  obtain ⟨g,w,inj⟩ := full_injection hs
  obtain ⟨R,hR,b,k⟩ := rowValue_const (g:=g) ad hk
  have l (x) (hx : M.mem x R) := (mem_tagged M (quot M) κ (leftTag M x)).mpr
    (.inl ⟨x,hR.1 x hx,rfl⟩)

  have imposs : ¬ M.mem b κ := by
    intro hb
    have E (x) (hx : M.mem x R) : read M g (leftTag M x) = rightTag M b := by
      have eq := k x hx
      unfold rowValue at eq
      split at eq
      next e =>
        obtain ⟨u,hu,p⟩ := e
        rw [p,project_right hu] at eq
        rwa [← eq]
      next => exact (mem_irrefl M κ (eq.symm ▸ hb)).elim
    obtain ⟨x,hx,_⟩ := full_other hR b
    obtain ⟨y,hy,ne⟩ := full_other hR x
    exact ne (op_inj (M:=M) (inj _ _ (l x hx) (l y hy) ((E x hx).trans (E y hy).symm))).2
  obtain ⟨u,d,v,i⟩ := full_map hR
  let f := fun x => pick M.empty fun z => read M g (leftTag M (u x)) = leftTag M z
  have vf : V (base M) f := by
    apply V.pick (r:=fun x z => read M g (leftTag M (u x)) = leftTag M z) (V.const _)
    unfold leftTag
    fo
  have ok (x) (hx : M.mem x (quot M)) :
      M.mem (f x) A ∧ read M g (leftTag M (u x)) = leftTag M (f x) := by
    have m := w _ (l _ (v _ hx))
    rcases (mem_tagged _ _ _ _).mp (hs.1 _ m) with ⟨z,hz,p⟩|⟨z,hz,p⟩
    · have eq : f x = z := pick_spec (p:=fun t => read M g (leftTag M (u x)) = leftTag M t)
        p (fun _ q => (op_inj (M:=M) (q.symm.trans p)).2)
      rw [eq]
      exact ⟨(ha _).mpr ⟨hz,p ▸ m⟩,p⟩
    · have eq := k _ (v _ hx)
      rw [p,rowValue_right hz] at eq
      exact (imposs (eq ▸ hz)).elim

  apply full_image vf (fun x hx => (ok x hx).1) _ (fun x hx => ((ha x).mp hx).1)
  intro x y hx hy e
  apply i x y hx hy
  have eq := (ok x hx).2.trans ((congrArg (leftTag M) e).trans (ok y hy).2.symm)
  exact (op_inj (M:=M) (inj _ _ (l _ (v x hx)) (l _ (v y hy)) eq)).2

def LandsLeft (M : Model.{u}) (g α : M.obj) :=
  ∃ q, M.mem q (quot M) ∧ read M g (rightTag M α) = leftTag M q

def Corresponds (M : Model.{u}) (κ g q α : M.obj) :=
  M.mem α κ ∧ read M g (rightTag M α) = leftTag M q

def inverseTag (M : Model.{u}) (κ g q : M.obj) := pick M.empty (Corresponds M κ g q)

theorem v_inverseTag {Γ : Type u} {A : Ctx M Γ} {q : Γ → M.obj}
    (κ g : M.obj) (h : V A q) : V A (fun t => inverseTag M κ g (q t)) := by
  apply V.pick (r:=fun t => Corresponds M κ g (q t)) (V.const _)
  unfold Corresponds rightTag leftTag
  fo

def InjectsTags (M : Model.{u}) (κ g : M.obj) :=
  ∀ x y, M.mem x κ → M.mem y κ →
    read M g (rightTag M x) = read M g (rightTag M y) → x = y

theorem inverseTag_spec {κ g q α : M.obj} (h : InjectsTags M κ g)
    (p : Corresponds M κ g q α) : inverseTag M κ g q = α :=
  pick_spec (p:=Corresponds M κ g q) p
    (fun β e => h β α e.1 p.1 (e.2.trans p.2.symm))

theorem exception_onto {κ g L : M.obj} (h : InjectsTags M κ g)
    (e : ∀ α, M.mem α L ↔ M.mem α κ ∧ LandsLeft M g α) :
    L = M.empty ∨ Onto (M:=M) (cantor M) (fun x => M.mem x L) := by
  by_cases ne : L = M.empty
  · exact .inl ne
  right
  obtain ⟨a,ha,_⟩ := M.foundation L ne
  let f := fun x => inverseTag M κ g (cls (view M x))
  let F := fun x => if M.mem (f x) L then f x else a
  have d : V (base M) f := v_inverseTag κ g (v_cls (RV.view (V.root M)))
  have df : V (base M) F := V.ite (d.mem (V.const L)) d (V.const a)
  obtain ⟨t,ht,k⟩ := graph_exists_on (cantor M) (B:=fun y => M.mem y L) df
    (by intro x _; unfold F; split <;> assumption)
  refine ⟨t,ht,?_⟩
  intro α hα
  obtain ⟨hκ,q,hq,hg⟩ := (e _).mp hα
  obtain ⟨x,rfl⟩ := (mem_quot _ _).mp hq
  have eq : f x.v = α := by
    unfold f
    rw [view_eq]
    exact inverseTag_spec h ⟨hκ,hg⟩
  have hx := (M.power_spec _ _).mpr x.sub
  have y := k x.v hx
  unfold F at y
  rw [eq,ite_eq_left hα] at y
  exact ⟨_,hx,y⟩

theorem full_right {κ θ S B : M.obj} (hk : InfiniteInitial M κ)
    (ht : IsTheta M θ) (hle : θ = κ ∨ M.mem θ κ) (hs : full M.mem S (sumSet M κ))
    (hb : ∀ x, M.mem x B ↔ M.mem x κ ∧ M.mem (rightTag M x) S) : full M.mem B κ := by
  obtain ⟨g,w,inj⟩ := full_injection hs
  have r (x) (hx : M.mem x κ) := (mem_tagged M (quot M) κ (rightTag M x)).mpr
    (.inr ⟨x,hx,rfl⟩)
  have i : InjectsTags M κ g := fun x y hx hy e =>
    (op_inj (M:=M) (inj _ _ (r x hx) (r y hy) e)).2
  obtain ⟨L,hL⟩ := sep (M:=M) κ (p:=LandsLeft M g)
    (by unfold LandsLeft rightTag leftTag; fo)
  obtain ⟨D,hD⟩ := sep (M:=M) κ (p:=fun x => ¬ M.mem x L) (by fo)
  have h := complement_full hk ht hle (fun x hx => ((hL x).mp hx).1) (exception_onto i hL) hD
  obtain ⟨u,d,v,iu⟩ := full_map h
  let f := fun x => project M κ (read M g (rightTag M (u x)))
  have vf : V (base M) f := v_project κ ((V.const g).rd ((V.const _).ord d))
  have ok (x) (hx : M.mem x κ) :
      M.mem (f x) B ∧ read M g (rightTag M (u x)) = rightTag M (f x) := by
    obtain ⟨a,b⟩ := (hD _).mp (v _ hx)
    have m := w _ (r _ a)
    rcases (mem_tagged _ _ _ _).mp (hs.1 _ m) with ⟨z,hz,p⟩|⟨z,hz,p⟩
    · exact (b ((hL _).mpr ⟨a,z,hz,p⟩)).elim
    · have eq : f x = z := by unfold f; rw [p,project_right hz]
      rw [eq]
      exact ⟨(hb _).mpr ⟨hz,p ▸ m⟩,p⟩
  apply full_image vf (fun x hx => (ok x hx).1) _ (fun x hx => ((hb x).mp hx).1)
  intro x y hx hy e
  apply iu x y hx hy
  have eq := (ok x hx).2.trans ((congrArg (rightTag M) e).trans (ok y hy).2.symm)
  exact i _ _ (h.1 _ (v x hx)) (h.1 _ (v y hy)) eq

theorem full_parts (ad : AD M) {κ θ S : M.obj} (hk : InfiniteInitial M κ)
    (ht : IsTheta M θ) (hle : θ = κ ∨ M.mem θ κ) (hs : full M.mem S (sumSet M κ)) :
    ∃ A B, full M.mem A (quot M) ∧ full M.mem B κ ∧ S = tagged M A B := by
  obtain ⟨A,hA⟩ := sep (M:=M) (quot M) (p:=fun x => M.mem (leftTag M x) S)
    (by unfold leftTag; fo)
  obtain ⟨B,hB⟩ := sep (M:=M) κ (p:=fun x => M.mem (rightTag M x) S)
    (by unfold rightTag; fo)
  refine ⟨A,B,full_left ad hk.1 hs hA,full_right hk ht hle hs hB,M.ext _ _ fun z => ?_⟩
  rw [mem_tagged]
  constructor
  · intro hz
    rcases (mem_tagged _ _ _ _).mp (hs.1 _ hz) with ⟨q,hq,rfl⟩|⟨a,ha,rfl⟩
    · exact .inl ⟨q,(hA q).mpr ⟨hq,hz⟩,rfl⟩
    · exact .inr ⟨a,(hB a).mpr ⟨ha,hz⟩,rfl⟩
  · rintro (⟨q,hq,rfl⟩|⟨a,ha,rfl⟩)
    · exact ((hA q).mp hq).2
    · exact ((hB a).mp ha).2

end InvariantsUniversality.Chapter6.InternalJ

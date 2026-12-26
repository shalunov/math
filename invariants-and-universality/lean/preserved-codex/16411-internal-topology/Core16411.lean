import BeyondMetrizableModels
import FiniteConditions16410

/-! Internal sets, sections and neighborhoods on the exact §16.4.10 carrier. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}}

def Meet (M : ZFCModel.{u}) (U V W : M.obj) := ∀ z, M.mem z W ↔ M.mem z U ∧ M.mem z V
def Closed (M : ZFCModel.{u}) (B : M.obj) :=
  ∀ U V W, M.mem U B → M.mem V B → Meet M U V W → M.mem W B

theorem meet (M : ZFCModel.{u}) (U V : M.obj) : ∃ W, Meet M U V W :=
  M.cut U (M.env V) (fun s => M.mem (s 0) (s 1)) (by sets16410)

theorem empty_sub (M : ZFCModel.{u}) (A : M.obj) : M.sub M.empty A :=
  fun _ h => (M.laws.empty_spec _ h).elim

theorem eq_sub {A B : M.obj} (s : M.sub A B) (t : M.sub B A) : A = B :=
  M.laws.ext _ _ fun x => ⟨s x,t x⟩

theorem meet_open {G : GroupCode M} {t U V : M.obj} (h : GroupTopology G t)
    (hu : M.mem U t) (hv : M.mem V t) : ∃ W, M.mem W t ∧ Meet M U V W := by
  obtain ⟨W,hw⟩ := meet M U V
  exact ⟨W,h.inter U V W hu hv hw,hw⟩

theorem locally_open {G : GroupCode M} {t U : M.obj} (h : GroupTopology G t)
    (l : ∀ x, M.mem x U → ∃ V, M.mem V t ∧ M.mem x V ∧ M.sub V U) :
    M.mem U t := by
  obtain ⟨B,hB⟩ := M.cut t (M.env U) (fun s => M.sub (s 0) (s 1)) (by sets16410)
  have e : U = M.sUnion B := by
    apply M.laws.ext
    intro x
    rw [M.laws.union_spec]
    exact ⟨fun hx => by obtain ⟨V,hv,hxv,s⟩ := l x hx; exact ⟨V,(hB V).mpr ⟨hv,s⟩,hxv⟩,
      fun ⟨V,hv,hx⟩ => ((hB V).mp hv).2 x hx⟩
  rw [e]
  exact h.unions _ fun _ h => ((hB _).mp h).1

theorem rdom {A B r x y : M.obj} {P : M.obj → M.obj → Prop}
    (h : M.Rel A B r P) (p : M.atPair r x y) : M.mem x A ∧ M.mem y B := by
  obtain ⟨a,b,ha,hb,e⟩ := h.1 _ p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨ha,hb⟩

theorem rat {A B r x y : M.obj} {P : M.obj → M.obj → Prop}
    (h : M.Rel A B r P) (p : M.atPair r x y) : P x y :=
  (h.2 _ _ (rdom h p).1 (rdom h p).2).mp p

theorem indexed {A B X k : M.obj} (h : M.AtMost B k) (s : ∀ U, M.mem U B → M.sub U X)
    (hA : ∀ U, M.mem U B → M.mem U A) :
    ∃ R, ∀ U, M.mem U B → ∀ x, M.mem x U → Refines M A R k x U := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨R,hr⟩ := M.relate X k (M.env f)
    (fun a => ∃ V, M.atPair (a 2) V (a 1) ∧ M.mem (a 0) V) (by sets16410)
  change M.Rel X k R (fun x i => ∃ V, M.atPair f V i ∧ M.mem x V) at hr
  refine ⟨R,?_⟩
  intro U hu x hx
  obtain ⟨hi,e⟩ := hf.2 _ hu
  refine ⟨_,U,hi,hA _ hu,hx,fun _ h => h,?_⟩
  intro y
  constructor
  · exact fun hy => (hr.2 _ _ (s _ hu _ hy) hi).mpr ⟨U,e,hy⟩
  · intro hy
    obtain ⟨V,p,v⟩ := rat hr hy
    exact (inj _ _ (pair_domain hf p).1 hu (map_at hf p)) ▸ v

theorem basic_section {G : GroupCode M} {t k : M.obj} (_h : GroupTopology G t)
    (w : WeightLE G t k) :
    ∃ B, M.AtMost B k ∧ M.sub B t ∧
      ∀ U, M.mem U t → ∀ x, M.mem x G.carrier → M.mem x U →
      ∃ V, M.mem V B ∧ M.mem x V ∧ M.sub V U := by
  obtain ⟨R,hR⟩ := w
  obtain ⟨B,hB⟩ := M.cut t (push k (M.env R))
    (fun s => ∃ i, M.mem i (s 1) ∧ ∀ y, M.mem y (s 0) ↔ M.atPair (s 2) y i)
    (by sets16410)
  obtain ⟨r,hr⟩ := M.relate B k (M.env R)
    (fun s => ∀ y, M.mem y (s 0) ↔ M.atPair (s 2) y (s 1)) (by sets16410)
  change M.Rel B k r (fun V i => Section M R i V) at hr
  refine ⟨B, disjoint_codes hr (fun V hv => ((hB V).mp hv).2) ?_,
    fun _ hv => ((hB _).mp hv).1,?_⟩
  · intro V W i _ _ _ v w
    exact M.laws.ext _ _ fun x => (v x).trans (w x).symm
  · intro U hu x hx hxu
    obtain ⟨i,V,hi,hv,hxv,sub,sec⟩ := hR U hu x hx hxu
    exact ⟨V,(hB _).mpr ⟨hv,i,hi,sec⟩,hxv,sub⟩

end IU16411.Top

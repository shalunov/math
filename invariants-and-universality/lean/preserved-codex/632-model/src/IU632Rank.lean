import IU632Lex
import IU632Sum

/-! Increasing enumeration of a subset of an internal ordinal. -/
open IU16410 IU823FO Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {κ A : M.obj}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem ordinal_member (hk : M.Ordinal κ) {a : M.obj} (h : M.mem a κ) :
    M.Ordinal a :=
  ⟨hk.2.1 _ h, fun _ hx => hk.2.1 _ (hk.1 _ h _ hx),
    fun x y hx hy => hk.2.2 x y (hk.1 _ h _ hx) (hk.1 _ h _ hy)⟩

theorem mem_irrefl (M : Model.{u}) (x : M.obj) : ¬ M.mem x x := by
  have hx : M.mem x (M.pair x x) := (M.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨a,ha,h⟩ := M.foundation (M.pair x x) (fun e => M.empty_spec _ (e ▸ hx))
  obtain rfl : a = x := ((M.pair_spec _ _ _).mp ha).elim id id
  exact fun k => h _ k ha

/-- Foundation on a separated counterexample set. No external well-foundedness
of the membership structure is needed. -/
theorem mem_induction {p : M.obj → Prop} (d : D (base M) p)
    (step : ∀ x, M.mem x A → (∀ y, M.mem y A → M.mem y x → p y) → p x) :
    ∀ x, M.mem x A → p x := by
  obtain ⟨B,hB⟩ := sep A d.neg
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hb := (hB x).mpr ⟨hx,hn⟩
  obtain ⟨y,hy,hmin⟩ := M.foundation B (fun e => M.empty_spec _ (e ▸ hb))
  obtain ⟨hya,hny⟩ := (hB y).mp hy
  exact hny (step y hya fun z hz hzy =>
    Classical.byContradiction fun h => hmin _ hzy ((hB _).mpr ⟨hz,h⟩))

/-- A transitive subset of an ordinal ends at its least omitted element. -/
theorem ordinal_initial (hk : M.Ordinal κ) (ha : sub M.mem A κ) (ht : M.isTrans A) :
    A = κ ∨ M.mem A κ := by
  obtain ⟨B,hB⟩ := sep (M:=M) κ (p:=fun x => ¬ M.mem x A) (by fo)
  by_cases h : B = M.empty
  · left
    exact M.ext _ _ fun x => ⟨ha x, fun hx => Classical.byContradiction fun hn =>
      M.empty_spec _ (h ▸ (hB x).mpr ⟨hx,hn⟩)⟩
  obtain ⟨x,hx,hmin⟩ := M.foundation B h
  obtain ⟨hxk,hnx⟩ := (hB x).mp hx
  have he : A = x := by
    apply M.ext
    intro y
    constructor
    · intro hy
      rcases hk.2.2 y x (ha y hy) hxk with rfl|k|k
      · exact (hnx hy).elim
      · exact k
      · exact (hnx (ht y hy x k)).elim
    · intro hy
      exact Classical.byContradiction fun hn => hmin _ hy ((hB _).mpr ⟨hk.1 x hxk _ hy,hn⟩)
  exact .inr (he.symm ▸ hxk)

namespace Rank

/-- The reads of an internal set witness the collapse equations through b. -/
private def Partial (M : Model.{u}) (A b f : M.obj) :=
  ∀ x, M.mem x A → (x = b ∨ M.mem x b) → ∀ y, M.mem y (read M f x) ↔
    ∃ z, M.mem z A ∧ M.mem z x ∧ y = read M f z

def rank (M : Model.{u}) (A x : M.obj) := pick M.empty fun y =>
  ∃ f, Partial M A x f ∧ y = read M f x

theorem v_rank {Γ : Type u} {C : Ctx M Γ} {x : Γ → M.obj} (A : M.obj) (h : V C x) :
    V C (fun a => rank M A (x a)) := by
  apply V.pick (r := fun a y => ∃ f, Partial M A (x a) f ∧ y = read M f (x a)) (V.const _)
  unfold Partial
  fo

private theorem agree {x f g : M.obj} (hx : M.mem x A) (ht : M.isTrans x)
    (hf : Partial M A x f) (hg : Partial M A x g) : read M f x = read M g x := by
  apply mem_induction (A:=A) (p:=fun z => (z = x ∨ M.mem z x) → read M f z = read M g z)
    (by fo) _ x hx (.inl rfl)
  intro z hz ih hzx
  apply M.ext
  intro y
  rw [hf z hz hzx, hg z hz hzx]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  apply and_congr_right
  intro hwz
  rw [ih w hw hwz (.inr (hzx.elim (fun e => e ▸ hwz) (fun h => ht z h w hwz)))]

private theorem value {x f : M.obj} (hx : M.mem x A) (ht : M.isTrans x)
    (hf : Partial M A x f) : rank M A x = read M f x := by
  apply pick_spec (p:=fun y => ∃ g, Partial M A x g ∧ y = read M g x) ⟨f,hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  exact agree hx ht hg hf

private theorem equation_of {x f : M.obj} (hk : M.Ordinal κ) (ha : sub M.mem A κ)
    (hx : M.mem x A) (hf : Partial M A x f) (y : M.obj) :
    M.mem y (rank M A x) ↔ ∃ z, M.mem z A ∧ M.mem z x ∧ y = rank M A z := by
  have ht := hk.2.1 x (ha _ hx)
  rw [value hx ht hf, hf x hx (.inl rfl)]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  apply and_congr_right
  intro hzx
  have h : Partial M A z f := by
    intro w hw hwz
    exact hf w hw (.inr (hwz.elim (fun e => e.symm ▸ hzx) (fun k => ht z hzx w k)))
  rw [value hz (hk.2.1 _ (ha _ hz)) h]

/-- At x the ranks on all earlier points already agree. Replacement collects
those values, and adjoining that range at x supplies the next partial trace. -/
private theorem exists_partial (hk : M.Ordinal κ) (ha : sub M.mem A κ) :
    ∀ x, M.mem x A → ∃ f, Partial M A x f := by
  apply mem_induction (p:=fun x => ∃ f, Partial M A x f) (by unfold Partial; fo)
  intro x hx ih
  obtain ⟨B,hB⟩ := sep (M:=M) A (p:=fun z => M.mem z x) (by fo)
  obtain ⟨R,hR⟩ := IU823FO.replace B (v_rank A (V.root M))
  let F := fun z => if z = x then R else rank M A z
  have d : V (base M) F := V.ite ((V.root M).eq (V.const x)) (V.const R) (v_rank A (V.root M))
  obtain ⟨g,hg,he⟩ := graph_exists_on (M:=M) A (B:=fun _ => True) d (fun _ _ => trivial)
  have prior (z) (hz : M.mem z A) (hzx : M.mem z x) : read M g z = rank M A z := by
    have hne : z ≠ x := fun e => mem_irrefl M x (e ▸ hzx)
    rw [read_spec hg (he z hz),show F z = rank M A z from ite_eq_right hne]
  refine ⟨g,?_⟩
  rintro w hw (rfl|hwx) y
  · rw [read_spec hg (he w hw),show F w = R from ite_eq_left rfl,hR]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨ha',hz'⟩ := (hB z).mp hz
      exact ⟨z,ha',hz',(prior z ha' hz').symm⟩
    · rintro ⟨z,hz,hzw,rfl⟩
      exact ⟨z,(hB z).mpr ⟨hz,hzw⟩,prior z hz hzw⟩
  · obtain ⟨f,hf⟩ := ih w hw hwx
    rw [prior w hw hwx,equation_of hk ha hw hf]
    apply exists_congr
    intro z
    apply and_congr_right
    intro hz
    apply and_congr_right
    intro hzw
    rw [prior z hz (hk.2.1 x (ha _ hx) w hwx z hzw)]

theorem equation (hk : M.Ordinal κ) (ha : sub M.mem A κ) {x : M.obj}
    (hx : M.mem x A) (y : M.obj) :
    M.mem y (rank M A x) ↔ ∃ z, M.mem z A ∧ M.mem z x ∧ y = rank M A z := by
  obtain ⟨_,hf⟩ := exists_partial hk ha x hx
  exact equation_of hk ha hx hf y

theorem injective (hk : M.Ordinal κ) (ha : sub M.mem A κ) {x y : M.obj}
    (hx : M.mem x A) (hy : M.mem y A) (h : rank M A x = rank M A y) : x = y := by
  rcases hk.2.2 x y (ha x hx) (ha y hy) with e|k|k
  · exact e
  · exact (mem_irrefl M _ ((equation hk ha hy _).mpr ⟨x,hx,k,h.symm⟩)).elim
  · exact (mem_irrefl M _ ((equation hk ha hx _).mpr ⟨y,hy,k,h⟩)).elim

theorem increasing (hk : M.Ordinal κ) (ha : sub M.mem A κ) {x y : M.obj}
    (hx : M.mem x A) (hy : M.mem y A) :
    M.mem (rank M A x) (rank M A y) ↔ M.mem x y := by
  rw [equation hk ha hy]
  refine ⟨?_,fun h => ⟨x,hx,h,rfl⟩⟩
  rintro ⟨z,hz,hzy,e⟩
  exact (injective hk ha hx hz e).symm ▸ hzy

theorem transitive (hk : M.Ordinal κ) (ha : sub M.mem A κ) {x : M.obj}
    (hx : M.mem x A) : M.isTrans (rank M A x) := by
  intro i hi j hj
  obtain ⟨y,hy,hyx,rfl⟩ := (equation hk ha hx i).mp hi
  obtain ⟨z,hz,hzy,rfl⟩ := (equation hk ha hy j).mp hj
  exact (equation hk ha hx _).mpr ⟨z,hz,hk.2.1 x (ha _ hx) y hyx z hzy,rfl⟩

theorem le_self (hk : M.Ordinal κ) (ha : sub M.mem A κ) :
    ∀ x, M.mem x A → rank M A x = x ∨ M.mem (rank M A x) x := by
  apply mem_induction (p:=fun x => rank M A x = x ∨ M.mem (rank M A x) x)
    (by repeat' first | with_reducible apply v_rank | fo1)
  intro x hx ih
  apply ordinal_initial (ordinal_member hk (ha x hx)) _ (transitive hk ha hx)
  intro i hi
  obtain ⟨z,hz,hzx,rfl⟩ := (equation hk ha hx i).mp hi
  rcases ih z hz hzx with e|k
  · rwa [e]
  · exact hk.2.1 x (ha x hx) _ hzx _ k

end Rank

/-- The range of the internal collapse is an initial segment of κ.
Its inverse enumerates A in strictly increasing order. -/
theorem ordertype_iso (hk : M.Ordinal κ) (ha : sub M.mem A κ) :
    ∃ β, (β = κ ∨ M.mem β κ) ∧ M.Ordinal β ∧
      ∃ f, graph M.mem f (fun i => M.mem i β) (fun x => M.mem x A) ∧
        (∀ x, M.mem x A → ∃! i, M.mem i β ∧ app M.mem f i x) ∧
        ∀ i j, M.mem i β → M.mem j β → (M.mem i j ↔ M.mem (read M f i) (read M f j)) := by
  obtain ⟨β,hβ⟩ := IU823FO.replace A (Rank.v_rank A (V.root M))
  have subκ : sub M.mem β κ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (hβ i).mp hi
    rcases Rank.le_self hk ha x hx with e|k
    · rw [e]; exact ha x hx
    · exact hk.1 x (ha _ hx) _ k
  have transβ : M.isTrans β := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := (hβ i).mp hi
    obtain ⟨y,hy,_,rfl⟩ := (Rank.equation hk ha hx j).mp hj
    exact (hβ _).mpr ⟨y,hy,rfl⟩
  have le := ordinal_initial hk subκ transβ
  have hbo : M.Ordinal β := le.elim (fun e => e.symm ▸ hk) (ordinal_member hk)
  let F := fun i => pick M.empty fun x => M.mem x A ∧ i = Rank.rank M A x
  have d : V (base M) F := by
    apply V.pick (r:=fun i x => M.mem x A ∧ i = Rank.rank M A x) (V.const _)
    exact ((V.last _).mem (V.const A)).and ((V.root M).up.eq (Rank.v_rank A (V.last _)))
  have inv (x) (hx : M.mem x A) : F (Rank.rank M A x) = x := by
    apply pick_spec (p:=fun y => M.mem y A ∧ Rank.rank M A x = Rank.rank M A y) ⟨hx,rfl⟩
    exact fun y hy => (Rank.injective hk ha hx hy.1 hy.2).symm
  have rule (i) (hi : M.mem i β) : M.mem (F i) A ∧ i = Rank.rank M A (F i) := by
    obtain ⟨x,hx,rfl⟩ := (hβ i).mp hi
    rw [inv x hx]
    exact ⟨hx,rfl⟩
  obtain ⟨f,hf,he⟩ := graph_exists_on (M:=M) β (B:=fun x => M.mem x A)
    d (fun i hi => (rule i hi).1)
  refine ⟨β,le,hbo,f,hf,?_,?_⟩
  · intro x hx
    have hi := (hβ _).mpr ⟨x,hx,rfl⟩
    have h := he _ hi
    rw [inv x hx] at h
    refine ⟨_,⟨hi,h⟩,?_⟩
    rintro j ⟨hj,happ⟩
    have e := (read_spec hf (he j hj)).symm.trans (read_spec hf happ)
    exact (rule j hj).2.trans (congrArg (Rank.rank M A) e)
  · intro i j hi hj
    obtain ⟨x,hx,rfl⟩ := (hβ i).mp hi
    obtain ⟨y,hy,rfl⟩ := (hβ j).mp hj
    rw [read_spec hf (he _ hi), read_spec hf (he _ hj), inv x hx, inv y hy]
    exact Rank.increasing hk ha hx hy

theorem ordertype (hk : M.Ordinal κ) (ha : sub M.mem A κ) :
    ∃ β, (β = κ ∨ M.mem β κ) ∧ Equinumerous M β A := by
  obtain ⟨β,hle,_,f,hf,hi,_⟩ := ordertype_iso hk ha
  exact ⟨β,hle,f,hf,hi⟩


/-- Restrict the inverse of a bijection to a nonempty subset of its domain.
Outside its image use a single fixed member as the default. -/
theorem onto_sub_equinumerous {X β T : M.obj} (hb : Equinumerous M β A)
    (ht : sub M.mem T β) (hne : T ≠ M.empty)
    (h : A = M.empty ∨ Onto (M:=M) X (fun a => M.mem a A)) :
    Onto (M:=M) X (fun a => M.mem a T) := by
  obtain ⟨z,hz,_⟩ := M.foundation T hne
  obtain ⟨f,hf,bij⟩ := hb
  rcases h with rfl|⟨g,hg,onto⟩
  · obtain ⟨a,⟨ha,_⟩,_⟩ := hf.2 z (ht z hz)
    exact (M.empty_spec a ha).elim
  let R := fun x y => M.mem y T ∧ M.mem (M.ordered y (read M g x)) f
  let F := fun x => pick z (R x)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    fo
  have typed (x) : M.mem (F x) T := by
    rcases (pick_iff z (R x) (F x)).mp rfl with ⟨hy,_⟩|⟨e,_⟩
    · exact hy.1
    · rwa [e]
  obtain ⟨j,hj,he⟩ := graph_exists_on (M:=M) X (B:=fun y => M.mem y T) d (fun x _ => typed x)
  refine ⟨j,hj,?_⟩
  intro y hy
  obtain ⟨a,⟨ha,hfa⟩,_⟩ := hf.2 y (ht y hy)
  obtain ⟨x,hx,hga⟩ := onto a ha
  have e : F x = y := by
    apply pick_spec (p:=R x)
    · unfold R
      rw [read_spec hg hga]
      exact ⟨hy,(app_iff M _ _ _).mp hfa⟩
    · rintro w ⟨hw,hm⟩
      rw [read_spec hg hga] at hm
      exact (bij a ha).unique ⟨ht w hw,(app_iff M _ _ _).mpr hm⟩ ⟨ht y hy,hfa⟩
  exact ⟨x,hx,e ▸ he x hx⟩

/-- The bound applies to any ordinal representative below or equal to κ,
in particular to the actual order type given above. -/
theorem theta_bound {κ θ A β : M.obj} (hk : M.Ordinal κ) (ht : IsTheta M θ)
    (hle : θ = κ ∨ M.mem θ κ) (hb : β = κ ∨ M.mem β κ) (he : Equinumerous M β A)
    (h : A = M.empty ∨ Onto (M:=M) (cantor M) (fun a => M.mem a A)) :
    M.mem β θ := by
  have bo : M.Ordinal β := hb.elim (fun e => e.symm ▸ hk) (ordinal_member hk)
  have small (u : sub M.mem θ β) : False :=
    ht.2.2.1 (onto_sub_equinumerous he u ht.2.1 h)
  rcases (ordinal_succ hk).2.2 β θ ((mem_succ M _ _).mpr hb.symm)
      ((mem_succ M _ _).mpr hle.symm) with e|k|k
  · exact (small (fun _ hx => e.symm ▸ hx)).elim
  · exact k
  · exact (small (bo.1 θ k)).elim

theorem theta_small {κ θ A : M.obj} (hk : M.Ordinal κ) (ht : IsTheta M θ)
    (hle : θ = κ ∨ M.mem θ κ) (ha : sub M.mem A κ)
    (h : A = M.empty ∨ Onto (M:=M) (cantor M) (fun a => M.mem a A)) :
    ∃ β, M.mem β θ ∧ Equinumerous M β A := by
  obtain ⟨β,hb,he⟩ := ordertype hk ha
  exact ⟨β,theta_bound hk ht hle hb he h,he⟩

end InvariantsUniversality.Chapter6.InternalJ

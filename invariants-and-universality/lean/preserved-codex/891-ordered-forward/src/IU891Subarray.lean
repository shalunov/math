import IU891Gates

/-! Standalone selected subarrays. An arbitrary internal injection
between the original finite or countable lists suffices. No extension
of its row map to a bijection is used. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

variable {J σ : M.obj}

theorem list_nat (h : lists M I a) (e : M.mem t I) : M.mem t M.omega := by
  rcases h.1 with g|g
  · exact g ▸ e
  · exact Slots.nat_sub ⟨_,g⟩ t e

def requested (M : Model.{u}) (J : M.obj) (i : N M) := M.mem i.v J
def addressOf (M : Model.{u}) (σ : M.obj) (i : N M) := asN M (read M σ i.v)

theorem requestedD (J : M.obj) : RowSet (requested M J) :=
  fun h => h.v.mem (V.const _)

theorem addressOf_in (σ : M.obj) : Inside (addressOf M σ) :=
  graph_exists (Num.norm ((V.const _).rd (Num.norm (V.root M)).v))

theorem addressOf_inj (src : lists M I a) (f : Maps M J I σ)
    (inj : ∀ x y, M.mem x J → M.mem y J → read M σ x = read M σ y → x = y) :
    OnRows (requested M J) (addressOf M σ) :=
  fun _ _ h k e => N.ext (inj _ _ h k
    (row_index (list_nat src (f.2 _ h)) (list_nat src (f.2 _ k)) e))

def subarray (M : Model.{u}) (J b σ x : M.obj) :=
  graphOn M J (fun t => attachDegree (param M b t) (read M x (read M σ t)))

theorem subarrayV (J b σ : M.obj) {x : Γ → M.obj} (d : V A x) :
    V A (fun z => subarray M J b σ (x z)) :=
  vgraph (V.const _) (attachV (RV.view ((V.const _).rd (V.last _)))
    (d.up.rd ((V.const σ).rd (V.last _))))

theorem subarray_maps (f : Maps M J I σ) (b : M.obj) (h : M.mem x (vectors M I)) :
    M.mem (subarray M J b σ x) (vectors M J) := by
  apply (mem_vectors _ _).mpr
  apply maps_graph (attachV (RV.view ((V.const b).rd (V.root M)))
    ((V.const x).rd ((V.const σ).rd (V.root M))))
  exact fun _ ht => attach_mem _ (((mem_vectors _ _).mp h).2 _ (f.2 _ ht))

theorem subarray_read (_src : lists M I a) (dst : lists M J b) (f : Maps M J I σ)
    (le : ∀ t, M.mem t J → TLe (param M a (read M σ t)) (param M b t)) (x y : Real M) :
    subarray M J b σ (vector M I a x) =
      vector M J b (fill (requested M J) (addressOf M σ) x y) := by
  apply maps_ext ((mem_vectors _ _).mp (subarray_maps f b (vector_in I a x)))
    (vector_maps _ _ _)
  intro t ht
  have e : (asN M t).v = t := congrArg N.v (asN_v (⟨_,list_nat dst ht⟩ : N M))
  have g : requested M J (asN M t) := by unfold requested; rwa [e]
  unfold subarray param
  rw [rd_graph (attachV (RV.view ((V.const b).rd (V.root M)))
    ((V.const _).rd ((V.const σ).rd (V.root M)))) ht,vector_get _ _ (f.2 _ ht),
    vector_get _ _ ht,fill_here (requestedD _) (addressOf_in _) g,addressOf,e]
  exact attach_translate (le _ ht) _

theorem selected_subarray (ad : AD M) (src : lists M I a) (dst : lists M J b)
    (f : Maps M J I σ)
    (inj : ∀ x y, M.mem x J → M.mem y J → read M σ x = read M σ y → x = y)
    (le : ∀ t, M.mem t J → TLe (param M a (read M σ t)) (param M b t)) (B : M.obj) :
    Fair M (fun x => M.mem (subarray M J b σ (vector M I a x)) B) ↔
      Fair M (fun y => M.mem (vector M J b y) B) := by
  have d : OneEvent (fun y => M.mem (vector M J b y) B) :=
    fun v => (vectorV J b v).mem (V.const B)
  apply Iff.trans _ (fill_fair ad (requestedD J) (addressOf_in σ) (addressOf_inj src f inj) d)
  apply fair_congr
  intro x
  apply Iff.trans (fair_constant (M:=M)).symm
  apply fair_congr
  intro y
  rw [subarray_read src dst f le x y]

def subarrayMap (M : Model.{u}) (I J b σ : M.obj) :=
  graphOn M (vectors M I) (subarray M J b σ)

theorem subarray_push (ad : AD M) (src : lists M I a) (dst : lists M J b)
    (f : Maps M J I σ)
    (inj : ∀ x y, M.mem x J → M.mem y J → read M σ x = read M σ y → x = y)
    (le : ∀ t, M.mem t J → TLe (param M a (read M σ t)) (param M b t)) :
    Maps M (vectors M I) (vectors M J) (subarrayMap M I J b σ) ∧
    ∀ B, M.sub B (vectors M J) → (M.mem B (coins M J b) ↔
      M.mem (pull M (vectors M I) (subarrayMap M I J b σ) B) (coins M I a)) := by
  have d := subarrayV J b σ (V.root M)
  refine ⟨maps_graph d (fun _ h => subarray_maps f b h),fun B h => ?_⟩
  rw [mem_coins,mem_coins,and_iff_right h,and_iff_right (pull_sub _ _ _),
    ← selected_subarray ad src dst f inj le B]
  apply fair_congr
  intro z
  rw [mem_pull,and_iff_right (vector_in _ _ _),subarrayMap,rd_graph d (vector_in _ _ _)]

end IU891.Ordered

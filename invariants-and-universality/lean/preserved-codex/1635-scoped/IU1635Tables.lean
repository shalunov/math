import IU1635Split
import IU1635Reals
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P C : Type u} [Preorder P] [Preorder C]
local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "T" => Stage θ
local notation "U" => TopRows T ν
local notation "L" => Row T V ν
local notation "B" => PosetRO P
namespace Joint
variable (e : P ≃o C × Prep θ ν)


def labels (t : I → Label P (succ ν)) : IU1637.Labels P ν (succ ν) :=
  ⟨fun y => (t y).piece, fun y => (t y).total, fun y _ _ h => (t y).apart h⟩

theorem trace_decides {t : I → Label P (succ ν)} {J K : Set T}
    {p : P} (ht : Probes (rows e) J t p) {H : IU1637.Table P (succ ν)}
    (hh : ∀ i j, Deciders (rows e) K (H i j)) (k : V) (y : I) :
    LocalDecision e (K ∪ J) p (IU1637.trace H (labels t) k y) := by
  intro r hr
  obtain ⟨s,hs,u,hu,hju,j,hj⟩ := ht r hr y
  obtain ⟨z,hz,v,hv,hkv,hv'⟩ := hh k j s
  let w := project e (K ∪ J) z
  have wu : w.val ≤ u := project_le e (hju.trans subset_union_right) (hz.trans hu)
  have wv : w.val ≤ v := project_le e (hkv.trans subset_union_left) hv
  have zw : z ≤ w.val := by
    change z ≤ (project e (K ∪ J) z).val
    rw [← e.le_iff_le]
    unfold project
    dsimp only
    erw [read_pack]
    refine ⟨le_rfl,le_rfl,inter_subset_left,?_,?_⟩
    · intro a
      by_cases ha : a ∈ K ∪ J
      · rw [retained_here _ _ ha]
      · rw [retained_there _ _ ha]
        exact empty_subset _
    · intro a ha b hb _
      rw [retained_here _ _ ha.2,retained_here _ _ hb.2]
  have hw := (condition_mono wu).trans hj
  refine ⟨z,hz.trans hs,w.val,zw,w.property,?_⟩
  rcases hv' with h | h
  · exact Or.inl (le_iSup_of_le j (le_inf hw ((condition_mono wv).trans h)))
  · right
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iSup_iff.2
    intro l
    by_cases hlj : j = l
    · subst l
      exact (le_compl_iff_disjoint_right.1 ((condition_mono wv).trans h)).mono_right inf_le_right
    exact ((t y).apart hlj).mono hw inf_le_left

theorem new_index {X : Type u} (f : X ↪ T) {K : Set T} (h : #K < #X) :
    ∃ i, f i ∉ K :=
  fresh ((mk_preimage_of_injective _ _ f.injective).trans_lt h)

theorem fresh_probe (h : Hyp (succ ν) θ ν) (p : P) (b : I ↪ V) :
    ∃ y, b y ∉ payload (low e p) :=
  new_index b ((payload_card_lt h.reg _).trans_eq (mk_ord_toType ν).symm)

theorem new_block (h : Hyp (succ ν) θ ν) {K : Set T} (hk : #K < θ) :
    ∃ f : V ↪ T, ∀ i, f i ∉ K := by
  have hl : succ ν ≤ #(Kᶜ : Set T) := by
    by_contra! hn
    have hs := (mk_union_le K Kᶜ).trans_lt (add_lt_of_lt h.big hk (hn.trans h.large))
    rw [union_compl_self,mk_univ,show #T = θ from mk_ord_toType _] at hs
    exact hs.false
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType _).trans_le hl)
  exact ⟨f.trans (Function.Embedding.subtype _),fun i => (f i).property⟩

include e in
theorem tables (h : Hyp (succ ν) θ ν) (hs : #P ≤ θ) (cc : CC P (succ ν))
    (hp : Protects P V ν) : Tables P (succ ν) θ ν := by
  refine ⟨tables_upper h hs cc,?_⟩
  intro μ hm H
  let M (i : Stage μ) : IU1637.Table P (succ ν) :=
    checkedGraphRead (succ ν).ord (succ ν).ord (H i)
  have hv := (mk_ord_toType (succ ν)).le
  obtain ⟨K,hk,hH⟩ := host_support h cc (rows e) (fun p => (low e p).dom_small) hm
    (prod_bound h.omega hv hv) (fun i z => M i z.1 z.2)
  obtain ⟨f,hf⟩ := new_block h hk
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp
    (((mk_ord_toType ν).trans_le h.nu.le).trans_eq (mk_ord_toType _).symm)
  refine ⟨fun x y => word e (f x) (b y),?_⟩
  intro i R t
  apply bot_unique
  intro p hpos
  have hmatch := (condition_le_iff _ _).2 hpos
  simp only [represents,le_iInf_iff] at hmatch
  obtain ⟨q,hq,J,hj,ht⟩ := probe_support h cc hp (rows e) (fun p => (low e p).dom_small) t p
  obtain ⟨x,hx⟩ := new_index f (((mk_union_le J (top e q).dom).trans_lt
    (add_lt_of_lt h.omega (hj.trans_lt h.nu) (top e q).dom_small)).trans_eq
    (mk_ord_toType _).symm)
  have hfj : f x ∉ J := fun hx' => hx (Or.inl hx')
  obtain ⟨u,hu,hb⟩ := fresh_top e h q (a := f x) (fun hx' => hx (Or.inr hx')) (range b)
    (Cardinal.mk_range_le.trans_lt ((mk_ord_toType ν).trans_lt h.nu))
  obtain ⟨v,hv',k,hk'⟩ := condition_choose (p := u) (D := (R x).piece)
    (by rw [(R x).total]; exact le_top)
  obtain ⟨y,hy⟩ := fresh_probe e h v b
  have hfx : f x ∉ K ∪ J := fun he => he.elim (hf x) hfj
  have htrace := trace_decides e ht (H := M i) (fun j l => hH i (j,l)) k y
  have hEq : condition v ≤ biimp (word e (f x) (b y)) (IU1637.trace (M i) (labels t) k y) := by
    apply partition_biimp _ _ (t y).piece (M i k) (t y).total
    intro l
    apply le_trans _ (le_himp_iff.mp (hmatch x y k l))
    exact le_inf (inf_le_left.trans (condition_mono (hv'.trans (hu.trans hq))))
      (inf_le_inf hk' le_rfl)
  exact (disagree e h ((mk_union_le _ _).trans_lt
      (add_lt_of_lt h.big hk (hj.trans_lt (h.nu.trans h.large)))) hfx
    (value_mono (e.monotone hv').2.1 _ (hb (mem_range_self y))) hy
    (fun r hr => htrace r (hr.trans (hv'.trans hu))) hEq).elim

end Joint

def trivialFactor (θ ν : Cardinal.{u}) : Prep θ ν ≃o PUnit.{u+1} × Prep θ ν where
  toFun p := (PUnit.unit,p)
  invFun z := z.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h => h.2, fun h => ⟨le_rfl,h⟩⟩

theorem prep_tables (h : Hyp Λ θ ν) : Tables (Q Λ θ ν) Λ θ ν := by
  obtain rfl := h.next
  exact Joint.tables (trivialFactor θ ν) h (prep_size h).le (prep_cc h)
    (coherent_preparation_middle_protection h.reg h.sm)

theorem reals_tables (h : Hyp Λ θ ν) : Tables (WithReals Λ θ ν) Λ θ ν := by
  obtain rfl := h.next
  exact Joint.tables (OrderIso.refl _) h (reals_size h) (reals_cc h) (reals_middle h)

end IU1635

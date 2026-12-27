import IntegralBlock1636

/-! Stage embeddings for moving labels. Representation, preservation,
and reflection all refer to the same local value. -/
noncomputable section
namespace IU.Model1636.Integral.Stage
open IU1632 IU1645 Sec
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
    {G : GroupName A lam} {h : G.abelian ⊤}
    (S : Stage h) (f : Key → Pt A) {u v : Word Key} {x y : Sec h}

theorem zeroWord (hu : active S.dom p u) (hd : ∀ j, (ord j : ℤ) ∣ u j) :
    restrict p (eval S.basis u) = 0 := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add i k w hi hk ih =>
    unfold active at hu
    rw [support_add_one hi hk] at hu
    have hw := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) fun j => by
      by_cases e : j = i
      · subst j;rw [Finsupp.notMem_support_iff.mp hi];exact dvd_zero _
      · simpa [e] using hd j
    have hk' : (ord i : ℤ) ∣ k := by simpa [Finsupp.notMem_support_iff.mp hi] using hd i
    obtain ⟨r,hr,hpr⟩ := hu i (Finset.mem_insert_self ..)
    obtain ⟨a,rfl⟩ := hk'
    rw [map_add,eval_one,map_add,hw,add_zero,map_zsmul,mul_comm,mul_smul]
    have e : restrict p (restrict r (S.basis i)) = restrict p (S.basis i) := (action h).down hpr _
    rw [← e,← map_zsmul,S.kill i r hr,map_zero,smul_zero]

theorem faithful (hp : ⊥ < p) (hu : active S.dom p u) (hv : active S.dom p v) :
    restrict p (eval S.basis u) = restrict p (eval S.basis v) ↔
    p ≤ (eval (atomGen f) u).agree (eval (atomGen f) v) := by
  rw [coord_eq f hp,← sub_eq_zero,← map_sub,← map_sub]
  exact ⟨S.indep p hp _ (hu.sub hv),S.zeroWord (hu.sub hv)⟩

theorem entryExists (x : Sec h) : ∃ d : Part A, ∀ p : A, ⊥ < p → ∀ u, active S.dom p u →
    restrict p x = restrict p (eval S.basis u) → p ≤ d.agree (eval (atomGen f) u) := by
  let D := {r : A // ∃ v, active S.dom r v ∧ restrict r x = restrict r (eval S.basis v)}
  let _ : Nonempty D := ⟨⟨⊥,0,fun _ hi => by simp at hi,restrict_iff.mpr bot_le⟩⟩
  obtain ⟨a,ha⟩ := Index.select (fun r : D => r.val) (le_refl (S.contains x))
  let out (r : D) := eval (atomGen f) r.property.choose
  refine ⟨a.mix out,fun p _ u hu he => local_order fun q hq hqp => ?_⟩
  obtain ⟨r,hr,hrq,i,hi⟩ := decideAt a hq
  have hrp := hrq.trans hqp
  have hri : r ≤ i.val :=
    (le_inf (hrp.trans ((action h).observe S.basis hu he)) hi).trans (ha i)
  obtain ⟨hv,he'⟩ := i.property.choose_spec
  have e := ((action h).eq_down hri he').symm.trans ((action h).eq_down hrp he)
  exact ⟨r,hr,hrq,Test.trans (hi.trans (a.mix_at out i))
    ((S.faithful f hr (hv.down hri) (hu.down hrp)).mp e)⟩

def entry (x : Sec h) := (S.entryExists f x).choose

theorem entry_at (hp : ⊥ < p) (hu : active S.dom p u)
    (he : restrict p x = restrict p (eval S.basis u)) :
    p ≤ (S.entry f x).agree (eval (atomGen f) u) :=
  (S.entryExists f x).choose_spec p hp u hu he

theorem access (hp : ⊥ < p) (hx : p ≤ S.contains x) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ u, active S.dom q u ∧
      restrict q x = restrict q (eval S.basis u) := (action h).read S.basis hp hx

theorem compare (hx : p ≤ S.contains x) (hy : p ≤ S.contains y) :
    p ≤ x.val.agree y.val ↔ p ≤ (S.entry f x).agree (S.entry f y) := by
  have aux (q : A) (hq : ⊥ < q) (hqp : q ≤ p) :
      ∃ b, ⊥ < b ∧ b ≤ q ∧
        (b ≤ x.val.agree y.val ↔ b ≤ (S.entry f x).agree (S.entry f y)) := by
    obtain ⟨r,hr,hrq,u,hu,he⟩ := S.access hq (hqp.trans hx)
    obtain ⟨b,hb,hbr,v,hv,hf⟩ := S.access hr (hrq.trans (hqp.trans hy))
    have he' : restrict b x = restrict b (eval S.basis u) := (action h).eq_down hbr he
    have hx' := S.entry_at f hb (hu.down hbr) he'
    have hy' := S.entry_at f hb hv hf
    refine ⟨b,hb,hbr.trans hrq,?_⟩
    rw [← restrict_iff,he',hf,S.faithful f hb (hu.down hbr) hv]
    exact ⟨fun g => Test.trans hx' (Test.trans g (hy'.trans_eq (Index.agree_symm _ _))),
      fun g => Test.trans (hx'.trans_eq (Index.agree_symm _ _)) (Test.trans g hy')⟩
  constructor <;> intro h' <;> refine local_order fun q hq hqp => ?_ <;>
    obtain ⟨b,hb,hbq,hb'⟩ := aux q hq hqp
  · exact ⟨b,hb,hbq,hb'.mp (hbq.trans (hqp.trans h'))⟩
  · exact ⟨b,hb,hbq,hb'.mpr (hbq.trans (hqp.trans h'))⟩

theorem sum_at (hx : p ≤ S.contains x) (hy : p ≤ S.contains y) :
    p ≤ (S.entry f (x+y)).agree (S.entry f x + S.entry f y) := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,u,hu,he⟩ := S.access hq (hqp.trans hx)
  obtain ⟨b,hb,hbr,v,hv,hf⟩ := S.access hr (hrq.trans (hqp.trans hy))
  have he' : restrict b x = restrict b (eval S.basis u) := (action h).eq_down hbr he
  have hx' := S.entry_at f hb (hu.down hbr) he'
  have hy' := S.entry_at f hb hv hf
  have hz := S.entry_at f (x := x+y) hb ((hu.down hbr).add hv) (by
    rw [map_add,map_add,map_add,he',hf])
  rw [map_add] at hz
  exact ⟨b,hb,hbr.trans hrq,Test.trans hz ((discrete A Block).symm ((discrete A Block).add hx' hy'))⟩
end IU.Model1636.Integral.Stage

import TernaryBasis1636

/-! Lift any locally independent family of target sections to an actual
embedding on mixed ordinal names. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Section
open IU1645 IU1632 Semi.Nodes
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {G H : GroupName A lam}
  (h : Elementary G p) {k : Elementary H ⊤}
  (L : W V →ₗ[K] Section k)

theorem assignment (x : Point A) : ∃ a : Index A (W V),
    ∀ q ≤ p, G.has q x → ∀ u, q ≤ a.piece u → Reads h q x u := by
  let f (u : W V) : A := (⨅ j : u.support, fresh h j.val) ⊓ x.agree (sum h u).val
  have hf : p ⊓ G.carrier x ≤ ⨆ u, f u := by
    refine dense fun b hn hb => ?_
    obtain ⟨c,hc,cb,u,hu⟩ := decompose h hn (hb.trans inf_le_left) (hb.trans inf_le_right)
    exact ⟨_,hc,cb,le_iSup_of_le u (le_inf (le_iInf fun j => hu.active j j.property) hu.atSum)⟩
  obtain ⟨a,ha⟩ := Index.select f hf
  refine ⟨a,fun b hb hx u hu => ?_⟩
  have t := (le_inf (le_inf hb hx) hu).trans (ha u)
  exact ⟨fun i hi => t.trans (inf_le_left.trans (iInf_le (fun j : u.support => fresh h j.val) ⟨i,hi⟩)), t.trans inf_le_right⟩

def send (x : Point A) : Point A := (assignment h x).choose.mix fun u => (L u).val

theorem read_at {x : Point A} {u : W V} (hq : q ≤ p) (hx : G.has q x)
    (hu : Reads h q x u) : q ≤ (send h L x).agree (L u).val := by
  let a := (assignment h x).choose
  refine dense fun b hn hb => ?_
  obtain ⟨c,hc,cb,v,hv⟩ := pick hn (le_top.trans_eq a.total.symm)
  have cq := cb.trans hb
  have e := Reads.unique (cq.trans hq) hc
    ((assignment h x).choose_spec c (cq.trans hq) (cq.trans hx) v hv) (hu.down cq) (refl _ _)
  subst v
  exact ⟨_,hc,cb,hv.trans (a.mix_at _ _)⟩

theorem read_generator (i : V) (hq : q ≤ p) (hi : q ≤ fresh h i) :
    q ≤ (send h L (gen h i).val).agree (L (basis i)).val := by
  refine read_at h L hq (hq.trans (gen h i).mem) ⟨?_,?_⟩
  · intro j hj
    rw [basis,Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hj
    subst j
    exact hi
  · rw [sum_basis]; exact refl _ _

def Independent : Prop := ∀ b : A, ⊥ < b → ∀ u, b ≤ (L u).val.agree H.unit → u = 0

theorem reflects (hl : Independent L) (hn : ⊥ < q) {u v : W V}
    (he : q ≤ (L u).val.agree (L v).val) : u = v := by
  apply (combine _ _).mp
  apply hl q hn
  rw [map_add,map_add]
  have e := add_congr (z := L v + L v) (t := L v + L v) le_top he (refl _ _)
  rw [← add_assoc (L v),three] at e
  exact e

theorem embedding (hl : Independent L) : G.embedsBy H p (send h L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq x hx
    refine dense fun b hn hb => ?_
    obtain ⟨c,hc,cb,u,hu⟩ := decompose h hn (hb.trans hq) (hb.trans hx)
    exact ⟨_,hc,cb,k.ab.1.ext _ le_top _ _ (le_top.trans (L u).mem)
      (rev (read_at h L (cb.trans (hb.trans hq)) (cb.trans (hb.trans hx)) hu))⟩
  · intro q hq x y hx hy
    constructor <;> intro he <;> refine dense fun b hn hb => ?_ <;>
      obtain ⟨c,hc,cb,u,hu⟩ := decompose h hn (hb.trans hq) (hb.trans hx)
    · have cq := cb.trans hb
      exact ⟨_,hc,cb,Test.trans (read_at h L (cq.trans hq) (cq.trans hx) hu)
        (rev (read_at h L (cq.trans hq) (cq.trans hy) (hu.move (rev (cq.trans he)))))⟩
    · obtain ⟨d,hd,dc,v,hv⟩ := decompose h hc (cb.trans (hb.trans hq)) (cb.trans (hb.trans hy))
      have dq := dc.trans (cb.trans hb)
      have eq := reflects L hl hd (Test.trans
        (rev (read_at h L (dq.trans hq) (dq.trans hx) (hu.down dc)))
        (Test.trans (dq.trans he) (read_at h L (dq.trans hq) (dq.trans hy) hv)))
      subst v
      exact ⟨_,hd,dc.trans cb,Test.trans (dc.trans hu.atSum) (rev hv.atSum)⟩
  · intro q hq x y hx hy
    refine dense fun b hn hb => ?_
    obtain ⟨c,hc,cb,u,hu⟩ := decompose h hn (hb.trans hq) (hb.trans hx)
    obtain ⟨d,hd,dc,v,hv⟩ := decompose h hc (cb.trans (hb.trans hq)) (cb.trans (hb.trans hy))
    have dq := dc.trans (cb.trans hb)
    have dp := dq.trans hq
    have hm : Reads h d (G.mul x y) (u+v) := by
      refine ⟨(hu.down dc).active.add hv.active,?_⟩
      rw [map_add]
      exact Test.trans (h.ab.1.mul_congr _ dp _ _ _ _ (dq.trans hx) (dq.trans hy)
        (dc.trans hu.atSum) hv.atSum) (rev (dp.trans (add_at _ _)))
    have g := read_at h L dp (h.ab.1.mul_mem _ dp _ _ (dq.trans hx) (dq.trans hy)) hm
    rw [map_add] at g
    exact ⟨_,hd,dc.trans cb,Test.trans g (Test.trans (le_top.trans (add_at _ _))
      (k.ab.1.mul_congr _ le_top _ _ _ _ (le_top.trans (L u).mem) (le_top.trans (L v).mem)
        (rev (read_at h L dp (dq.trans hx) (hu.down dc)))
        (rev (read_at h L dp (dq.trans hy) hv))))⟩
  · have hu : Reads h p G.unit 0 := by
      refine ⟨fun i hi => by simp at hi,?_⟩
      rw [map_zero]; exact refl _ _
    simpa only [map_zero,val_zero] using read_at h L le_rfl h.ab.1.unit_mem hu

end IU.Model1636.Hosts.Ternary.Section

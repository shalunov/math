import TensorParity1636
import TensorMap1636

/-! A countable family of Borel pieces computes the input group sum.
On each piece the output coordinates are explicit input coordinates. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
variable {A U : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)
  {s t l : Sheet} {x : Page A s} {y : Page A t} {z w : Point A}

abbrev Pick (s t : Sheet) := Σ l : Sheet, l → (s ⊕ t)
def sub (x : Page A s) (y : Page A t) (g : Pick s t) : Page A g.1 :=
  fun i => cat x y (g.2 i)
def piece (x : Page A s) (y : Page A t) (g : Pick s t) : A :=
  domain (sub x y g) ⊓ van (cat (cat x y) (sub x y g))

theorem count_pick : Countable (Pick s t) := by infer_instance

theorem borel_add {x : Args A U → Page A s} {y : Args A U → Page A t}
    (hx : BP x) (hy : BP y) (g : Pick s t) :
    Borel (fun w => piece (x w) (y w) g) ∧ BP (fun w => sub (x w) (y w) g) := by
  have h : BP (fun w => sub (x w) (y w) g) := fun i => (hx.cat hy) (g.2 i)
  exact ⟨h.domain_test.inf (borel_van ((hx.cat hy).cat h)),h⟩

include hr in
theorem piece_correct (hx : Represents r p x z) (hy : Represents r p y w)
    (g : Pick s t) (hg : p ≤ piece x y g) :
    Represents r p (sub x y g) ((group code).mul z w) := by
  refine ⟨hg.trans inf_le_left,fun q qp a ha => ?_⟩
  refine trace_cases hr x fun b bq f hf => trace_cases hr y fun c cb d hd => ?_
  by_contra ne
  have hc : ⊥ < c := lt_of_le_not_ge bot_le (fun h => ne (h.trans bot_le))
  have cp := cb.trans (bq.trans qp)
  have h := (van_exact hr (((hf.down cb).cat hd).cat (ha.down (cb.trans bq))) hc).mp
    (cp.trans (hg.trans inf_le_right))
  rw [vec_cat,vec_cat,combine] at h
  apply ne
  rw [← h]
  exact (hx.2 _ cp _ (hf.down cb)).add (hy.2 _ cp d hd)


include hr in
theorem choose_piece {v : Page A l} {a : s → J} {b : t → J} {d : l → J}
    (hx : Trace r p x a) (hy : Trace r p y b) (hv : Trace r p v d) (h : p ≤ domain v)
    (e : vec (cat a b) = vec d) (hp : ⊥ < p) :
    ∃ g : Pick s t, p ≤ piece x y g := by
  have hd := valid_inj hp h hv
  choose k hk using fun i => vec_mem (e.symm ▸ vec_in hd i : d i ∈ (vec (cat a b)).support)
  let g : Pick s t := ⟨l,k⟩
  have ht : Trace r p (sub x y g) d := by
    intro i j
    have a' := (hx.cat hy) (k i) j
    rw [hk] at a'
    exact a'
  refine ⟨g,le_inf (le_iInf fun i => ?_) ((van_exact hr ((hx.cat hy).cat ht) hp).mpr ?_)⟩
  · have he (j : l) (m : Fin 2) : Agree p (v j m) (sub x y g j m) :=
      fun n => (hv j m n).trans (ht j m n).symm
    exact (first_eq (x := v) (y := sub x y g) (Equiv.refl l) he i i.val p le_rfl).mp
      (le_iInf_iff.mp h i)
  rw [vec_cat,e,double]

include hr in
theorem pieces_cover (hx : Represents r p x z) (hy : Represents r p y w) :
    p ≤ ⨆ g, piece x y g := by
  refine Semi.Nodes.dense fun b hn bp => ?_
  obtain ⟨c,hc,cb,l,v,hv⟩ := cover hr ((group code).mul z w) hn
  refine ⟨_,hc,cb,trace_cases hr x fun d dc a ha => trace_cases hr y fun e ed f hf =>
    trace_cases hr v fun m me g hg => ?_⟩
  by_contra ne
  have hm := lt_of_le_not_ge bot_le (fun h => ne (h.trans bot_le))
  have mc := me.trans (ed.trans dc)
  have mp := mc.trans (cb.trans bp)
  have ht := ha.down (me.trans ed)
  have hu := hf.down me
  have eq := ground_eq hm ((hx.2 _ mp _ ht).add (hy.2 _ mp _ hu)) (hv.2 _ mc g hg)
  obtain ⟨k,hk⟩ := choose_piece hr ht hu hg (mc.trans hv.1) ((vec_cat a f).trans eq) hm
  exact ne (le_iSup_of_le k hk)

end IU.Model1636.Hosts.Binary.Chart

import IU222CertifiedDefinability

open IU16410 IU823FO IU823FO.Machine IU821FO Classical
open IU225.FiniteCert

noncomputable section
namespace IU222FO.CertifiedRecoding

universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 4800

private def Reject (r s : Real M) (d v : N M) : Prop :=
  ¬ ∃ w, Checks (bit r) (hi d) v (bit s v) w

private theorem rejectD {r s : Γ → Real M} {d v : Γ → N M}
    (hr : RV A r) (hs : RV A s) (hd : Num A d) (hv : Num A v) :
    D A (fun a => Reject (r a) (s a) (d a) (v a)) := by
  unfold Reject
  apply D.neg; apply D.exN
  exact checksD hr.up hs.up hd.up.hi hv.up (Num.norm (V.last A))

private def failAt (r s : Real M) (d : N M) : N M :=
  pick 0 (Smallest (Reject r s d))

private theorem failAtD (r s : Real M) : Num (base M) (fun t => failAt r s (asN M t)) := by
  unfold failAt Smallest
  apply Num.pick
  apply D.and
  · exact rejectD (RV.const _) (RV.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))
  · apply D.allN
    exact ((Num.norm (V.last _)).lt (Num.norm (V.last (base M))).up).imp
      (rejectD (RV.const _) (RV.const _) (Num.norm (V.root M)).up.up (Num.norm (V.last _))).neg

private theorem failAt_spec {r s : Real M} {d : N M}
    (h : ¬ Recognizes r s (hi d)) : Reject r s d (failAt r s d) := by
  obtain ⟨v,hv⟩ := Machine.least (P := Reject r s d)
    (rejectD (RV.const _) (RV.const _) (Num.const _) (Num.norm (V.root M))) (by
      unfold Recognizes at h
      exact not_forall.mp h)
  rw [failAt,pick_spec hv (fun _ h => h.eq hv)]
  exact hv.1

/-- An open stage asks for a positive output certificate at this input;
the failed coordinates of all earlier candidates are specified by one
internal finite table, and only shorter witnesses are tested here. -/
def Stage (tag i b k : N M) (r s : Real M) : Prop :=
  lo b = i ∧ lo i = tag ∧
    (∃ w, Checks (bit r) (hi i) k (bit s k) w) ∧
    ∀ d, d < i → lo d = tag → ∀ w, w < k →
      ¬ Checks (bit r) (hi d) (look (hi b) d) (bit s (look (hi b) d)) w

theorem stageD {tag i b k : Γ → N M} {r s : Γ → Real M}
    (ht : Num A tag) (hi : Num A i) (hb : Num A b) (hk : Num A k)
    (hr : RV A r) (hs : RV A s) :
    D A (fun a => Stage (tag a) (i a) (b a) (k a) (r a) (s a)) := by
  unfold Stage
  apply D.and (hb.lo.eq hi); apply D.and (hi.lo.eq ht); apply D.and
  · apply D.exN
    exact checksD hr.up hs.up hi.up.hi hk.up (Num.norm (V.last A))
  · apply D.allN
    let d := Num.norm (V.last A)
    apply D.imp (d.lt hi.up); apply D.imp (d.lo.eq ht.up)
    apply D.allN
    let w := Num.norm (V.last A.up)
    exact (w.lt hk.up.up).imp
      (checksD hr.up.up hs.up.up d.up.hi (hb.up.up.hi.look d.up) w).neg

theorem all_stages_iff {tag i : N M} {r s : Real M} :
    (∃ b, ∀ k, Stage tag i b k r s) ↔ Smallest (Tagged tag r s) i := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨⟨(hb 0).2.1,fun k => (hb k).2.2.1⟩,?_⟩
    intro d hd hd'
    obtain ⟨w,hw⟩ := hd'.2 (look (hi b) d)
    exact (hb (S w)).2.2.2 d hd hd'.1 w (next _) hw
  · rintro ⟨⟨ht,h⟩,least⟩
    let f := failAt r s
    have fIn : Inside f := graph_exists (failAtD r s)
    let b := cp i (tab i f)
    refine ⟨b,fun k => ⟨lo_cp _ _,ht,h k,?_⟩⟩
    intro d hd dt w _ hw
    have fail : ¬ Recognizes r s (hi d) := fun ok => least d hd ⟨dt,ok⟩
    have test := failAt_spec fail
    apply test
    refine ⟨w,?_⟩
    simpa only [b,hi_cp,look_tab fIn hd,f] using hw

private theorem lo_le (w : N M) : lo w ≤ w := by
  have h := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = w) (lo w)).mp rfl
  rcases h with ⟨⟨b,e⟩,_⟩|⟨e,_⟩
  · calc
      lo w ≤ cp (lo w) b := cpL _ _
      _ = w := e
  · rw [e]; exact zle _

private theorem join_prefix {r s r' s' : Real M} {n : N M}
    (h : Agree (join r s) (join r' s') (ev n)) :
    Agree r r' n ∧ Agree s s' n := by
  constructor
  · intro i hi
    exact ((join_spec r s i).1.symm.trans (h _ (IU823FO.trans (next _) (evlt hi)))).trans
      (join_spec r' s' i).1
  · intro i hi
    exact ((join_spec r s i).2.symm.trans (h _ (evlt hi))).trans (join_spec r' s' i).2

/-- Decisive open fronts are actual words of the model, including at
its internally finite nonstandard indices. -/
theorem stage_open {tag i b k : N M} {r s : Real M} (h : Stage tag i b k r s) :
    ∃ w, InCyl (join r s) w ∧
      ∀ x y, InCyl (join x y) w → Stage tag i b k x y := by
  obtain ⟨cw,good⟩ := h.2.2.1
  obtain ⟨m,lim⟩ := finite_bound (f := look (hi b))
    (graph_exists ((Num.const (hi b)).look (Num.norm (V.root M)))) i
  let n := S (plus (lo cw) (plus k m))
  have klt : k < n := llt (ll (leP k m) (leQ (lo cw) (plus k m))) (next _)
  have mlt : m < n := llt (ll (leQ k m) (leQ (lo cw) (plus k m))) (next _)
  have clt : lo cw < n := llt (leP _ _) (next _)
  refine ⟨Cyl (join r s) (ev n),own _ _,fun x y hx => ?_⟩
  have eq := join_prefix (agreeCyl hx)
  refine ⟨h.1,h.2.1,⟨cw,(check_of_prefix (fun j hj => eq.1 j (IU823FO.trans hj clt))
    (eq.2 k klt)).mp good⟩,?_⟩
  intro d hd dt w hw hc
  have l : lo w < n := llt (lo_le w) (IU823FO.trans hw klt)
  exact h.2.2.2 d hd dt w hw
    ((check_of_prefix (fun j hj => eq.1 j (IU823FO.trans hj l))
      (eq.2 _ (llt (lim d hd) mlt))).mpr hc)

/-- An output-one witness from a received recoding index. The index is
supplied as a singleton real on the valid arm; the open test itself
never presupposes a valid index or total code. -/
def DecodesOne (r a : Real M) (i : N M) : Prop :=
  ∃ c w, bit a c = 1 ∧ Checks (bit r) (hi c) i 1 w

theorem decodesOneD {r a : Γ → Real M} {i : Γ → N M}
    (hr : RV A r) (ha : RV A a) (hi : Num A i) :
    D A (fun x => DecodesOne (r x) (a x) (i x)) := by
  unfold DecodesOne
  apply D.exN; apply D.exN
  let c := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  let ones : Real M := ⟨M.omega,fun _ h => h⟩
  have bit_ones (j : N M) : bit ones j = 1 := IU821FO.bit_one.mpr j.ok
  exact ((ha.up.up.bit.call c).eq (Num.const 1)).and
    ((checksD hr.up.up (RV.const ones) c.hi hi.up.up w).congr (fun x => by rw [bit_ones]))

theorem decodes_open {r a : Real M} {i : N M} (h : DecodesOne r a i) :
    ∃ w, InCyl (join r a) w ∧
      ∀ x y, InCyl (join x y) w → DecodesOne x y i := by
  obtain ⟨c,w,hc,h⟩ := h
  let n := S (plus (lo w) c)
  have wlt : lo w < n := llt (leP _ _) (next _)
  have clt : c < n := llt (leQ _ _) (next _)
  refine ⟨Cyl (join r a) (ev n),own _ _,fun x y hx => ?_⟩
  have eq := join_prefix (agreeCyl hx)
  exact ⟨c,w,(eq.2 c clt).symm.trans hc,checks_prefix (fun j hj =>
    eq.1 j (IU823FO.trans hj wlt)) h⟩

theorem recognizes_readback {r s a : Real M} {c : N M}
    (hs : Recognizes r s (hi c)) (ha : ∀ j, bit a j = 1 ↔ j = c) :
    ∀ i, DecodesOne r a i ↔ bit s i = 1 := by
  intro i
  constructor
  · rintro ⟨j,w,hj,h⟩
    obtain rfl := (ha _).mp hj
    obtain ⟨v,hv⟩ := hs i
    exact checks_unique hv h
  · intro h
    obtain ⟨w,hw⟩ := hs i
    exact ⟨c,w,(ha _).mpr rfl,h ▸ hw⟩

end IU222FO.CertifiedRecoding

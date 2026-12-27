import IU863Reduction
import J821Paste
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}


namespace Kraft
/-- Each basic cylinder appears exactly once, at the first level at
which it is hit. Redundant names in the original bank are harmless. -/
def fresh (E : Real M) (k w : N M) :=
  ∃ r : Real M, w = Cyl r (lo w) ∧
    Machine.Smallest (fun n => stage E k n r) (lo w)

def coveredBefore (E : Real M) (k m : N M) (r : Real M) :=
  ∃ w, w < m ∧ fresh E k w ∧ InCyl r w

def cell (w : N M) (r : Real M) := InCyl r w

variable {E : Real M} {k L m w : N M}

theorem freshD (E : Real M) (k : N M) (v : Num A i) :
    D A (fun a => fresh E k (i a)) := by
  apply D.exR
  let x := RV.view (V.last A)
  have t := stageD (RV.const E) (Num.const k) v.up.lo x
  apply D.and (v.up.eq (cylD x v.up.lo))
  apply D.and t
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact (n.lt v.up.up.lo).imp (stageD (RV.const E) (Num.const k) n x.up).neg

theorem beforeD {x : Γ → Real M} (E : Real M) (k : N M) (v : Num A i) (r : RV A x) :
    D A (fun a => coveredBefore E k (i a) (x a)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  exact (n.lt v.up).and ((freshD E k n).and (inCylD r.up n))

theorem beforeR (E : Real M) (k m : N M) : Region M (coveredBefore E k m) :=
  fun r => beforeD E k (Num.const _) r

theorem beforeSize (E : Real M) (k L : N M) (v : Num A i) :
    Num A (fun a => size (coveredBefore E k (i a)) L) := by
  apply countD (P:=fun a => slice (coveredBefore E k (i a)) L)
  apply D.exR
  let x := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD x (Num.const _))).and (beforeD E k v.up.up x)

theorem fresh_at {r : Real M} (h : fresh E k w) (e : InCyl r w) :
    w = Cyl r (lo w) ∧ Machine.Smallest (fun n => stage E k n r) (lo w) := by
  obtain ⟨s,hs,d⟩ := h
  have a : Agree s r (lo w) := (show InCyl s w from by
    have u := own s (lo w)
    exact (congrArg (InCyl s) hs).mpr u).same e
  refine ⟨hs.trans (cyl_eq a), stageL E k _ _ _ a d.1,fun i hi p => d.2 i hi ?_⟩
  exact stageL E k i r s (fun j hj => (a j (trans hj hi)).symm) p

theorem fresh_exists {r : Real M} (h : OpenAt E k r) :
    ∃ w, fresh E k w ∧ InCyl r w := by
  obtain ⟨n,u⟩ := Machine.least (P:=fun n => stage E k n r)
    (stageD (RV.const _) (Num.const _) (Num.norm (V.root M)) (RV.const _))
    ((covered E r k).mp h)
  refine ⟨Cyl r n,⟨r,?_,?_⟩,own _ _⟩
  · rw [Cyl,lo_tab]; rfl
  · rwa [Cyl,lo_tab]

theorem disjoint (u : fresh E k m) (r : Real M) (h : cell m r)
    (p : coveredBefore E k m r) : False := by
  obtain ⟨w,hw,e,q⟩ := p
  obtain ⟨a,d⟩ := fresh_at e q
  obtain ⟨b,l⟩ := fresh_at u h
  exact ne_of_lt hw (a.trans (by rw [d.eq l]; exact b.symm))

theorem cellR (w : N M) : Region M (cell w) := fun v => inCylD v (Num.const _)
theorem cellL (w : N M) : Local (lo w) (cell w) := fun _ _ a h => InCyl.transfer h a

theorem cell_one (w : N M) : size (cell w) (lo w) = 1 := by
  obtain ⟨r,hr⟩ := realize w
  apply Card.value
  apply Card.one (a:=Cyl r (lo w))
  intro t
  constructor
  · rintro ⟨x,rfl,d⟩; exact cyl_eq (InCyl.same d hr)
  · rintro rfl; exact ⟨r,rfl,hr⟩

theorem charge_cell (h : lo w ≤ L) (k : N M) :
    stretch (size (cell w) L) k = pow2 (plus k (rem L (lo w))) := by
  have e : plus (lo w) (rem L (lo w)) = L := (comm _ _).trans (rem_spec h)
  have t := size_scale (cellR w) (cellL w) (rem L (lo w))
  rw [e,cell_one] at t
  rw [t,← stretch_assoc,comm]
  rfl

theorem before_succ (u : fresh E k m) (h : lo m ≤ L) :
    size (coveredBefore E k (S m)) L =
      plus (size (coveredBefore E k m) L) (size (cell m) L) := by
  rw [comm]
  apply size_add (cellR m) (beforeR _ _ _) ((cellL m).upward h) (disjoint u)
  intro r
  constructor
  · rintro ⟨w,hw,e,q⟩
    rcases ltS.mp hw with rfl|a
    · exact .inl q
    · exact .inr ⟨w,a,e,q⟩
  · rintro (h|⟨w,hw,e,q⟩)
    · exact ⟨m,next _,u,h⟩
    · exact ⟨w,trans hw (next _),e,q⟩

def width (E : Real M) (k m : N M) :=
  if fresh E k m then lo m else lengths k m

theorem width_in (E : Real M) (k : N M) : Inside (width E k) := by
  apply graph_exists
  unfold width lengths
  apply Num.cond (freshD E k (Num.norm (V.root M))) <;> fd

theorem rem_decr (L m : N M) : pow2 (rem L (S m)) ≤ pow2 (rem L m) := by
  rw [rem_step]
  rcases casesN (rem L m) with e|⟨i,e⟩
  · rw [e,pred0]; exact refl _
  · rw [e,pred_s,pow_step]; exact leP _ _

theorem width_budget (E : Real M) (k L m : N M)
    (fits : ∀ i, i < m → width E k i ≤ L) :
    plus (cost (width E k) k m L) (pow2 (rem L m)) ≤
      plus (stretch (size (coveredBefore E k m) L) k) (pow2 L) := by
  apply D.ind (r:=fun m => (∀ i, i < m → width E k i ≤ L) →
    plus (cost (width E k) k m L) (pow2 (rem L m)) ≤
      plus (stretch (size (coveredBefore E k m) L) k) (pow2 L)) _ _ _ m fits
  · obtain ⟨g,eq⟩ := (width_in E k).repr
    rw [eq]
    apply D.imp; · fd
    apply Num.le
    · unfold cost pow2 rem; fx
    · apply Num.add
      · exact stretchD (beforeSize E k L (Num.norm (V.root M))) (Num.const _)
      · exact Num.const _
  · intro _
    rw [cost_zero (width_in _ _),rem_zero,zp]
    exact leQ _ _
  intro n ih f
  have u := ih (fun i hi => f i (trans hi (next _)))
  have t := f n (next n)
  rw [cost_step (width_in E k)]
  by_cases v : fresh E k n
  · have e : width E k n = lo n := ite_eq_left v
    rw [e] at t
    rw [e,before_succ v t,stretch_add,charge_cell t]
    have swap (a b d : N M) : plus (plus a b) d = plus (plus a d) b := by
      rw [add_assoc,comm b d,← add_assoc]
    rw [swap,swap _ _ (pow2 L)]
    exact monoL _ (ll (monoR _ (rem_decr _ _)) u)
  · have e : width E k n = plus k (S n) := ite_eq_right v
    rw [e] at t
    have w := Sle.mp (ll (leQ k _) t)
    rw [e,rem_cancel t,add_assoc,← pow_step,← rem_grow w (rem_spec (.inr w))]
    exact ll u (monoL _ (stretch_mono _
      (size_mono (beforeR _ _ _) (beforeR _ _ _) L
        (fun _ ⟨i,l,p⟩ => ⟨i,trans l (next _),p⟩))))

theorem cost_double {l : Fn M} (hl : Inside l) (k m L : N M) :
    cost l (S k) m L = plus (cost l k m L) (cost l k m L) := by
  apply D.ind (r:=fun n => cost l (S k) n L = plus (cost l k n L) (cost l k n L))
    _ _ _ m
  · obtain ⟨g,e⟩ := hl.repr; rw [e]; unfold cost pow2; fx
  · rw [cost_zero hl,cost_zero hl,p0]
  · intro i h
    rw [cost_step hl,cost_step hl,h,sp,pow_step,add_swap]

theorem budget (h : Bound E (S k)) (m L : N M)
    (f : ∀ i, i < m → width E (S k) i ≤ L) :
    cost (width E (S k)) k m L ≤ pow2 L := by
  have cmp : size (coveredBefore E (S k) m) L ≤ charge E (S k) L := by
    apply size_mono (beforeR _ _ _) (stageR E (S k) L)
    rintro r ⟨i,hi,u,w⟩
    have q := f i hi
    rw [width,ite_eq_left u] at q
    exact stage_mono q r (fresh_at u w).2.1
  have s := ll (stretch_mono (S k) cmp) ((bound_iff _ _).mp h L)
  have b := ll (leP _ _) (ll (width_budget _ _ _ _ f) (monoL _ s))
  rw [cost_double (width_in _ _)] at b
  apply cancel_stretch (n:=S 0)
  rw [stretch_s,stretch_s,stretch_zero,stretch_zero]; exact b

/-- Normalize the public finite-level open-row certificate to the
    original dyadic cover. Unused indices consume a geometric tail. -/
theorem thin_ae {P : Real M → Prop} (h : ∀ k, Thin (fun a => ¬ P a) k) : AE P := by
  intro k
  obtain ⟨E,e,v⟩ := h (S k)
  refine ⟨width E (S k),fun p => look (lo p) (hi p),width_in E _,?_,budget e,?_⟩
  · apply graph_exists; fw
  intro r hr
  obtain ⟨w,u,t⟩ := fresh_exists (v _ hr)
  refine ⟨w,fun j hj => ?_⟩
  rw [width,ite_eq_left u] at hj
  simp only [lo_cp,hi_cp]; exact t j hj

end Kraft

end IU863
end

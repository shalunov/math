import IU863Borel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Chart
variable {a b c C E : Real M} {n m : N M}

/-- All witnesses use the model's own naturals. Zero is the default
if the relevant existential statement is false. -/
def allAt (C a : Real M) (i j : N M) :=
  ∀ k, OpenAt C (cp i (cp j k)) a
def root (E a : Real M) := minim (fun k => ¬ OpenAt E k a)
def yes (C a : Real M) (i : N M) := minim (allAt C a i)
def no (C a : Real M) (i j : N M) :=
  minim (fun k => ¬ OpenAt C (cp i (cp j k)) a)
def wordAt (C a : Real M) (i : N M) :=
  minim (fun w => Mark C i w ∧ InCyl a w)

def key (C E a : Real M) (i : N M) :=
  cp (bit a i) (cp (root E a) (cp (yes C a i)
    (cp (no C a (lo i) (hi i)) (wordAt C a i))))

theorem allD (v : RV A x) (w : RV A y) (h : Num A i) (l : Num A j) :
    D A (fun t => allAt (x t) (y t) (i t) (j t)) := by
  apply D.allN
  exact openD v.up (h.up.cp (l.up.cp (Num.norm (V.last _)))) w.up

theorem keyD (v : RV A x) (w : RV A y) (r : RV A z) (h : Num A i) :
    Num A (fun t => key (x t) (y t) (z t) (i t)) := by
  let p := Num.norm (V.last A)
  exact (bitD r h).cp ((minD (P:=fun t k => ¬ OpenAt (y t) k (z t))
    (openD w.up p r.up).neg).cp ((minD (P:=fun t => allAt (x t) (z t) (i t))
    (allD v.up r.up h.up p)).cp ((minD (P:=fun t k =>
      ¬ OpenAt (x t) (cp (lo (i t)) (cp (hi (i t)) k)) (z t))
      (openD v.up (h.up.lo.cp (h.up.hi.cp p)) r.up).neg).cp
      (minD (P:=fun t j => Mark (x t) (i t) j ∧ InCyl (z t) j)
        ((markD v.up h.up p).and (inCylD r.up p))))))

def Near (C E a b : Real M) (m : N M) :=
  ∀ i, i < m → key C E a i = key C E b i

theorem nearD (C E : Real M) (v : RV A x) (r : RV A y) (h : Num A i) :
    D A (fun t => Near C E (x t) (y t) (i t)) := by
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt h.up).imp ((keyD (RV.const _) (RV.const _) v.up u).eq
    (keyD (RV.const _) (RV.const _) r.up u))

theorem Near.mono (p : Near C E a b n) (l : m ≤ n) : Near C E a b m :=
  fun _ t => p _ (tll t l)
theorem Near.symm (p : Near C E a b n) : Near C E b a n :=
  fun _ t => (p _ t).symm
theorem Near.trans (p : Near C E a b n) (q : Near C E b c n) : Near C E a c n :=
  fun _ t => (p _ t).trans (q _ t)
theorem Near.agree (p : Near C E a b n) : Agree a b n :=
  fun _ t => (cp_inj (p _ t)).1

def name (C E a : Real M) (n : N M) := tab n (key C E a)
theorem nameD (C E : Real M) (v : RV A x) (h : Num A i) :
    Num A (fun t => name C E (x t) (i t)) :=
  h.tab (keyD (RV.const _) (RV.const _) v.up (Num.norm (V.last _)))
theorem keyIn (C E a : Real M) : Inside (key C E a) :=
  graph_exists (keyD (RV.const _) (RV.const _) (RV.const _) (Num.norm (V.root _)))

theorem same_name (e : name C E a n = name C E b m) : n = m ∧ Near C E a b n := by
  have v := congrArg lo e
  unfold name at v e
  rw [lo_tab,lo_tab] at v
  subst m
  refine ⟨rfl,fun i h => ?_⟩
  rw [← look_tab (keyIn C E a) h,e,look_tab (keyIn C E b) h]

theorem root_ok (h : Good E a) : ¬ OpenAt E (root E a) a :=
  (min_spec (P:=fun i => ¬ OpenAt E i a)
    (fun v => (openD (RV.const _) v (RV.const _)).neg) (not_forall.mp h)).1
theorem yes_ok {i : N M} (h : ∃ j, allAt C a i j) : allAt C a i (yes C a i) :=
  (min_spec (P:=allAt C a i)
    (fun v => allD (RV.const _) (RV.const _) (Num.const _) v) h).1
theorem no_ok {i j : N M} (h : ¬allAt C a i j) :
    ¬ OpenAt C (cp i (cp j (no C a i j))) a :=
  (min_spec (P:=fun k => ¬ OpenAt C (cp i (cp j k)) a)
    (fun v => (openD (RV.const _) ((Num.const _).cp ((Num.const _).cp v)) (RV.const _)).neg)
    (not_forall.mp h)).1
theorem word_ok {i : N M} (h : OpenAt C i a) :
    Mark C i (wordAt C a i) ∧ InCyl a (wordAt C a i) :=
  (min_spec (P:=fun j => Mark C i j ∧ InCyl a j)
    (fun v => (markD (RV.const _) (Num.const _) v).and (inCylD (RV.const _) v)) h).1
 
/-- The approximants can be chosen arbitrarily close in their raw
bits while agreeing on a fixed initial segment of the witness chart. -/
def Cluster (C E : Real M) (P : Real M → Prop) (a : Real M) :=
  ∃ L : Fn M, Inside L ∧ ∀ n : N M, ∃ c, P c ∧
    (∀ i, i < n → key C E c i = L i) ∧ Agree a c n

variable {P : Real M → Prop}
theorem Cluster.good (p : Cluster C E P a) (h : ∀ x, P x → Good E x) : Good E a := by
  obtain ⟨L,_,u⟩ := p
  intro e
  obtain ⟨w,r,d⟩ := e (lo (hi (L 0)))
  obtain ⟨c,q,v,g⟩ := u (S (lo w))
  rw [← v 0 (ltS.mpr (zle _)),key,hi_cp,lo_cp] at r
  exact root_ok (h _ q) ⟨w,r,d.transfer (g.mono (.inr (next _)))⟩

theorem Cluster.positive (p : Cluster C E P a) {i : N M}
    (h : ∀ x, P x → ∃ j, allAt C x i j) : ∃ j, allAt C a i j := by
  obtain ⟨L,_,u⟩ := p
  let j := lo (hi (hi (L i)))
  refine ⟨j,fun k => ?_⟩
  let z := cp i (cp j k)
  let w := hi (hi (hi (hi (L z))))
  let d := S (plus (plus i z) (lo w))
  obtain ⟨b,q,v,g⟩ := u d
  have m : i < d := ltS.mpr (ll (leP _ _) (leP _ _))
  have l : z < d := ltS.mpr (ll (leQ _ _) (leP _ _))
  have e : j = yes C b i := by unfold j; rw [← v i m,key,hi_cp,hi_cp,lo_cp]
  have f : w = wordAt C b z := by unfold w; rw [← v z l,key,hi_cp,hi_cp,hi_cp,hi_cp]
  have t : OpenAt C z b := by unfold z; rw [e]; exact yes_ok (h _ q) _
  have x : Mark C z w ∧ InCyl b w := f.symm ▸ word_ok t
  exact ⟨w,x.1,x.2.transfer (fun _ r => (g _ (trans (tll r (leQ _ _)) (next _))).symm)⟩

theorem Cluster.negative (p : Cluster C E P a) {i : N M}
    (h : ∀ x, P x → ¬∃ j, allAt C x i j) : ¬∃ j, allAt C a i j := by
  obtain ⟨L,_,u⟩ := p
  rintro ⟨j,t⟩
  let z := cp i j
  let k := lo (hi (hi (hi (L z))))
  obtain ⟨w,r,d⟩ := t k
  obtain ⟨b,q,v,g⟩ := u (S (plus z (lo w)))
  have e : k = no C b i j := by
    unfold k; rw [← v z (ltS.mpr (leP _ _)),key,hi_cp,hi_cp,hi_cp,lo_cp]
    unfold z; rw [lo_cp,hi_cp]
  rw [e] at r
  exact no_ok (i:=i) (j:=j) (fun x => h _ q ⟨j,x⟩)
    ⟨w,r,d.transfer (g.mono (ll (leQ _ _) (.inr (next _))))⟩

/-- A fiber for one actual record in one column of the graph. -/
def Inverse (G : M.obj) (E r : Real M) (i : N M) (a : Real M) :=
  Good E a ∧ ∃ y, Rel G a y ∧ col y i = r

theorem inverseD (G : M.obj) (E : Real M) (v : RV A x) (h : Num A i) (t : RV A y) :
    D A (fun p => Inverse G E (x p) (i p) (y p)) := by
  apply D.and (allOpenD (RV.const _) t).neg
  apply D.exR
  let u := RV.view (V.last A)
  exact (relD (V.const _) t.up u).and
    (((colD u h.up).v.eq v.up.v).congr (fun _ => ⟨Real.ext,congrArg Real.v⟩))

theorem Cluster.inverse {G : M.obj} {i : N M} {r : Real M}
    (p : Cluster C E P a) (d : Borel G C) (h : ∀ x, P x → Inverse G E r i x) :
    Inverse G E r i a := by
  obtain ⟨y,b⟩ := d.2.1 a
  refine ⟨p.good (fun _ e => (h _ e).1),y,b,ext_one (fun l => ?_)⟩
  have eq (x) (v : P x) : bit r l = 1 ↔ ∃ j, allAt C x (cp i l) j := by
    obtain ⟨_,z,t,w⟩ := h x v
    rw [← w,col_bit]; exact (read_rel d.1).mp t _
  rw [col_bit,((read_rel d.1).mp b _)]
  refine ⟨fun v => ?_,fun e => p.positive (fun x t => (eq x t).mp e)⟩
  exact Classical.byContradiction (fun e => p.negative
    (i:=cp i l) (fun x t u => e ((eq x t).mpr u)) v)
end Chart

end IU863.Labels
end

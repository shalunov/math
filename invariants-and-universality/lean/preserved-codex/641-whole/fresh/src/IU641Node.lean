import IU641Finite
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}


def out (F : M.obj) (p : N M) (x : M.obj) :=
  pick M.empty (IsSeq fun i => read M F (front p x i))
def sample (F : M.obj) (p : N M) := out F p (hub p)

theorem outV (F : M.obj) {p : Γ → N M} {x : Γ → M.obj} (hp : Num A p) (hx : V A x) :
    V A (fun a => out F (p a) (x a)) := by
  unfold out
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply frontV | fo2

theorem sampleV (F : M.obj) {p : Γ → N M} (hp : Num A p) :
    V A (fun a => sample F (p a)) := outV F hp (hubV hp)

theorem out_eq (F : M.obj) (p : N M) (x : M.obj) (i : N M) :
    arr M (out F p x) i = read M F (front p x i) := by
  apply seq_read (x:=fun j => read M F (front p x j))
  apply pick_set
  exact seq_exists ((V.const F).rd (frontV (Num.const _) (V.const _) (Num.norm (V.root M))))

def Diff (X : M.obj) (r d : N M) := ∃ i j, i < threeN M ∧ j < threeN M ∧
  ¬ (digit M (arr M X i) r d ↔ digit M (arr M X j) r d)
def Flat (X : M.obj) (r d : N M) := ∀ b, b < d → ¬ Diff X r b
def Settled (X : M.obj) (l d : N M) :=
  ∀ r, r < l → Flat X r d → ∀ b, ¬ Diff X r b
def Same (X Y : M.obj) (l d : N M) :=
  ∀ i, i < threeN M → ∀ r, r < l → ∀ b, b < d →
    (digit M (arr M X i) r b ↔ digit M (arr M Y i) r b)
def Sound (F : M.obj) (p : N M) := ∀ x, Cone p x →
  (∀ i, i < threeN M → TailFrom M (L p) (arr M (out F p x) i) (read M F x)) ∧
  Settled (out F p x) (L p) (depth p) ∧ Same (sample F p) (out F p x) (L p) (depth p)

def Next (F : M.obj) (e p q : N M) :=
  K p < K q ∧ L p < L q ∧ depth p < depth q ∧
  (∀ i, i < threeN M → ∀ r, r < K p →
    read M (front p (hub p) i) r.v = read M (front q (hub q) i) r.v) ∧
  (∀ i r d, d < depth p → (Record M (sample F q) i r d ↔ Record M (sample F p) i r d)) ∧
  (∃ r d, L p ≤ r ∧ depth p ≤ d ∧ d < depth q ∧ Record M (sample F q) e r d) ∧
  ∀ i r d, depth p ≤ d → d < depth q → Record M (sample F q) i r d → i = e

theorem diffD {X : Γ → M.obj} {r d : Γ → N M} (hx : V A X) (hr : Num A r)
    (hd : Num A d) : D A (fun a => Diff (X a) (r a) (d a)) := by
  unfold Diff arr digit; fo

theorem settledD {X : Γ → M.obj} {l d : Γ → N M} (hx : V A X) (hl : Num A l)
    (hd : Num A d) : D A (fun a => Settled (X a) (l a) (d a)) := by
  unfold Settled Flat
  repeat' first | with_reducible apply diffD | fo2

theorem sameD {X Y : Γ → M.obj} {l d : Γ → N M} (hx : V A X) (hy : V A Y) (hl : Num A l)
    (hd : Num A d) : D A (fun a => Same (X a) (Y a) (l a) (d a)) := by
  unfold Same arr digit; fo

theorem soundD (F : M.obj) {p : Γ → N M} (hp : Num A p) :
    D A (fun a => Sound F (p a)) := by
  unfold Sound TailFrom arr L depth
  repeat' first | with_reducible apply coneD | with_reducible apply settledD |
    with_reducible apply sameD | with_reducible apply outV | with_reducible apply sampleV | fo2

theorem nextD (F : M.obj) {e p q : Γ → N M} (he : Num A e) (hp : Num A p) (hq : Num A q) :
    D A (fun a => Next F (e a) (p a) (q a)) := by
  unfold Next K L depth
  repeat' first | with_reducible apply recordD | with_reducible apply sampleV |
    with_reducible apply frontV | with_reducible apply hubV | fo2

theorem Flat.atBit (h : Flat X r d) (hi : i < threeN M) (hj : j < threeN M)
    {b : N M} (hb : b < d) :
    digit M (arr M X i) r b ↔ digit M (arr M X j) r b :=
  Classical.byContradiction fun ne => h _ hb ⟨i,j,hi,hj,ne⟩

theorem record_flat (h : Record M X i r d) : Flat X r d := by
  rintro b hb ⟨j,k,hj,hk,ne⟩
  exact ne (record_earlier h hj hk hb)

theorem record_diff (h : Record M X i r d) : Diff X r d :=
  ⟨i,third i i,h.1,(third_spec i i).1,(h.2 _ (third_spec i i).1 (third_spec i i).2.1).2⟩

theorem Same.symm (h : Same X Y l d) : Same Y X l d :=
  fun i a r b j c => (h i a r b j c).symm
theorem Same.trans {Z : M.obj} (h : Same X Y l d) (t : Same Y Z l d) : Same X Z l d :=
  fun i a r b j c => (h i a r b j c).trans (t i a r b j c)
theorem Same.diff (h : Same X Y l d) (hr : r < l) (hb : b < d) (t : Diff X r b) :
    Diff Y r b := by
  obtain ⟨i,j,a,c,ne⟩ := t
  exact ⟨i,j,a,c,fun e => ne ((h i a r hr b hb).trans (e.trans (h j c r hr b hb).symm))⟩
theorem Same.carry (h : Same X Y l d) (hr : r < l) (hb : b < d) (t : Record M X i r b) :
    Record M Y i r b := by
  have e (j) (hj : j < threeN M) (u) (hu : u < d) := h j hj r hr u hu
  refine ⟨t.1,?_⟩
  intro j hj ne
  obtain ⟨a,c⟩ := t.2 _ hj ne
  exact ⟨fun u hu => (e i t.1 u (IU823FO.trans hu hb)).symm.trans
    ((a _ hu).trans (e j hj u (IU823FO.trans hu hb))),
    fun p => c ((e i t.1 b hb).trans (p.trans (e j hj b hb).symm))⟩

end Trio
end IU641.FO

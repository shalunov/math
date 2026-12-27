import IU873Limit
import IU873Compact
/-! Inverse continuity on an internal closed piece. Single-valuedness
comes from the actual Borel graph and two fixed programs. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def Recovers (B : Real M) (G : M.obj) (p q : N M) (s r : Real M) :=
  (∀ i, padded (join B s) p i = bit r i) ∧
    ∃ y, Rel G r y ∧ ∀ i, padded y q i = bit s i

def PieceDomain (B : Real M) (G : M.obj) (p q : N M) (W : Real M) :=
  ∀ a, ¬ OpenAt W 0 a → ∃ r, Recovers B G p q a r

variable {B s r W C Y : Real M} {G : M.obj} {p q : N M}

theorem programs_of_equiv (t : Rel G r Y) (d : TLe r Y)
    (u : degree Y = degree (join B s)) : ∃ p q, Recovers B G p q s r := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp u
  obtain ⟨p,h⟩ := padded_complete (d.trans a)
  obtain ⟨q,g⟩ := padded_complete ((join_r _ _).trans b)
  exact ⟨p,q,h,Y,t,g⟩

theorem injective_on {a : Real M} (g : Borel G C) (c : Recovers B G p q s r)
    (d : Recovers B G p q a r) : s = a := by
  obtain ⟨_,y,h,u⟩ := c
  obtain ⟨_,z,k,v⟩ := d
  obtain rfl := Real.ext (g.2.2 _ _ _ h k)
  exact Real.by_bit fun i => (u i).symm.trans (v i)

theorem foundD (v : RV A x) (u : Num A i) (l : Num A j) (r : Num A k)
    (b : Num A t) : D A fun a => Found (x a) (i a) (j a) (k a) (t a) := by
  apply D.exN
  let w := Num.norm (V.last A)
  let z := Num.norm (V.last A.up)
  apply D.and (w.lt b.up)
  apply D.and
  · apply D.and (acceptsD v.up u.up l.up w)
    apply D.allN
    exact (z.lt w.up).imp (acceptsD v.up.up u.up.up l.up.up z).neg
  exact ((w.look u.hi.up).look l.up).bool.eq r.up

def separates (B s r W : Real M) (p i n : N M) (a : Real M) :=
  stage W 0 n a ∨ (i < n ∧ bit a i = bit s i) ∨
    ∃ j, j < n ∧ ∃ v, Found (join B a) p j v n ∧ v ≠ bit r j

theorem separatesD (B s r W : Real M) (p i : N M) :
    ChoiceDef M (separates B s r W p i) := by
  intro Δ A n a u h
  apply D.or (stageD (RV.const _) (Num.const _) u h)
  apply D.or (((Num.const i).lt u).and ((bitD h (Num.const _)).eq (Num.const _)))
  apply D.exN
  let j := Num.norm (V.last A)
  apply D.and (j.lt u.up)
  apply D.exN
  let v := Num.norm (V.last A.up)
  exact (foundD (IU881.joinV (RV.const _) h.up.up) (Num.const _) j.up v u.up.up).and
    (v.eq (bitD (RV.const _) j.up)).neg

theorem separatesL (B s r W : Real M) (p i n : N M) :
    Local n (separates B s r W p i n) := by
  rintro a b d (h|⟨l,e⟩|⟨j,l,v,t,w⟩)
  · exact .inl (stageL _ _ _ _ _ d h)
  · exact .inr (.inl ⟨l,(d i l).symm.trans e⟩)
  refine .inr (.inr ⟨j,l,v,found_local _ _ _ _ _ _ ?_ t,w⟩)
  intro k u
  rcases parity k with ⟨z,rfl|rfl⟩
  · exact (join_spec _ _ _).1.trans (join_spec _ _ _).1.symm
  exact (join_spec _ _ _).2.trans ((d z (llt (leP z z) (trans (next _) u))).trans
    (join_spec _ _ _).2.symm)

theorem separates_mono (B s r W : Real M) (p i : N M) {n m : N M} (l : n ≤ m) (a) :
    separates B s r W p i n a → separates B s r W p i m a := by
  rintro (h|⟨e,v⟩|⟨j,t,v,⟨k,b,d,u⟩,w⟩)
  · exact .inl (stage_mono l _ h)
  · exact .inr (.inl ⟨tll e l,v⟩)
  exact .inr (.inr ⟨j,tll t l,v,⟨k,tll b l,d,u⟩,w⟩)

theorem separation_cover (g : Borel G C) (c : Recovers B G p q s r)
    (d : PieceDomain B G p q W) (i : N M) (a) :
    ∃ n, separates B s r W p i n a := by
  by_cases o : OpenAt W 0 a
  · obtain ⟨n,t⟩ := (covered _ _ _).mp o
    exact ⟨n,.inl t⟩
  by_cases b : bit a i = bit s i
  · exact ⟨S i,.inr (.inl ⟨next _,b⟩)⟩
  obtain ⟨u,v⟩ := d a o
  have h : ¬ ∀ j, bit u j = bit r j := by
    intro t
    obtain rfl := Real.by_bit t
    exact b (congrArg (fun z => bit z i) (injective_on g c v).symm)
  obtain ⟨j,l⟩ := not_forall.mp h
  have e := v.1 j
  have y := pad_binary e
  rw [padded,ite_eq_left y] at e
  let k := first (join B a) p j
  refine ⟨plus (S j) (S k),.inr (.inr ⟨j,tll (next _) (leP _ _),bit u j,?_,l⟩)⟩
  exact (found_iff _ _ _ _ _).mpr ⟨y _ (refl _),tll (next k) (leQ _ _),e⟩

/-- The conclusion is stronger than inverse continuity. All disagreeing
preimages are excluded by one fixed finite stage of the open complement. -/
theorem inverse_window (g : Borel G C) (c : Recovers B G p q s r)
    (d : PieceDomain B G p q W) (i : N M) :
    ∃ k, ∀ n, k ≤ n → ∀ a,
      (∀ j, j < n → padded (join B a) p j = bit r j) →
      stage W 0 k a ∨ bit a i = bit s i := by
  obtain ⟨k,l⟩ := compact_test (separatesD B s r W p i) (separatesL _ _ _ _ _ _)
    (fun h => separates_mono _ _ _ _ _ _ h) (separation_cover g c d i)
  refine ⟨k,fun n u a t => ?_⟩
  rcases l a with h|⟨_,e⟩|⟨j,v,w,e,q⟩
  · exact .inl h
  · exact .inr e
  have eq := t j (tll v u)
  have b := pad_binary eq
  rw [padded,ite_eq_left b] at eq
  exact (q (((found_iff _ _ _ _ _).mp e).2.2.symm.trans eq)).elim

end IU873.Machine

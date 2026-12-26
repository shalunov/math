import IU881Slots
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}

namespace Slots
open IU823FO.Machine
variable {k n m e l b : N M} {L x y : M.obj}

def liveBit (M : Model.{u}) (x : M.obj) (b k e t : N M) :=
  (∃ j, j ≤ plus k e ∧ slot b k j = t ∧
    ((j < k ∧ M.mem j.v x) ∨ j = plus k e)) ∨
  ((¬ ∃ j, j ≤ plus k e ∧ slot b k j = t) ∧ M.mem t.v x)

theorem at_slot {j : N M} (h : j ≤ plus k e) :
    liveBit M x b k e (slot b k j) ↔ (j < k ∧ M.mem j.v x) ∨ j = plus k e := by
  constructor
  · rintro (⟨t,_,g,p⟩|⟨g,_⟩)
    · obtain rfl := slot_inj g; exact p
    · exact (g ⟨_,h,rfl⟩).elim
  · exact fun p => .inl ⟨_,h,rfl,p⟩

theorem at_data {j : N M} (h : j < k) :
    liveBit M x b k e (slot b k j) ↔ M.mem j.v x := by
  rw [at_slot (le_of_lt (tll h (leP _ _))),or_iff_left (ne_of_lt (tll h (leP _ _))),
      and_iff_right h]

theorem at_marker {j : N M} (h : j ≤ e) :
    liveBit M x b k e (slot b k (plus k j)) ↔ j = e := by
  rw [at_slot (monoR _ h),or_iff_right (fun a => nlt (leP _ _) a.1)]
  exact ⟨cancel,congrArg _⟩

def pack (M : Model.{u}) (x : M.obj) (b k m e : N M) :=
  cut M m.v fun t => liveBit M x b k e (plus k (asN M t))

theorem liveD {j : Γ → N M} (b k : N M) (v : V A f) (d : Num A i) (u : Num A j) :
    D A fun a => liveBit M (f a) b k (i a) (j a) := by
  unfold liveBit slot; fd

theorem packV (b k m : N M) (v : V A f) (d : Num A i) :
    V A fun a => pack M (f a) b k m (i a) :=
  vcut (V.const _) (liveD _ _ v.up d.up ((Num.const _).add (Num.norm (V.last _))))

theorem pack_mem (t : M.obj) :
    M.mem t (pack M x b k m e) ↔ M.mem t m.v ∧ liveBit M x b k e (plus k (asN M t)) :=
  mem_cut _ (liveD _ _ (V.const _) (Num.const _) ((Num.const _).add (Num.norm (V.root _)))) _

theorem pack_read (h : pack M x b k m e = pack M y b k m l) {j : N M}
    (low : k ≤ j) (high : j < plus k m) :
    liveBit M x b k e j ↔ liveBit M y b k l j := by
  obtain ⟨t,ht,rfl⟩ := (split_sum _ _ _ high).resolve_left (nlt low)
  have w : M.mem t.v (pack M x b k m e) ↔ M.mem t.v (pack M y b k m l) := by rw [h]
  rwa [pack_mem,pack_mem,asN_v,and_iff_right (show M.mem t.v m.v from ht),and_iff_right (show M.mem t.v m.v from ht)] at w

theorem pack_le (h : pack M x b k m e = pack M y b k m l)
    (u : matched M L b k (plus k m) e x) : l ≤ e := by
  apply (total l e).resolve_right
  intro hel
  have w := pack_read h (slot_high _ _ _) u.1
  rw [at_marker (refl e),at_marker (le_of_lt hel)] at w
  exact ne_of_lt hel (w.mp rfl)

theorem unpack_bit (h : pack M x b k m e = pack M y b k m e)
    (u : matched M L b k (plus k m) e x)
    (v : matched M L b k (plus k m) e y)
    (j : N M) (hj : j < plus k m) : M.mem j.v x ↔ M.mem j.v y := by
  rcases split_lt j k with a|a
  · have d := llt (slot_mono (le_of_lt (tll a (leP k e)))) u.1
    have w := pack_read h (slot_high _ _ _) d
    rwa [at_data a,at_data a] at w
  by_cases q : ∃ t, t ≤ plus k e ∧ slot b k t = j
  · obtain ⟨t,ht,rfl⟩ := q
    exact (u.2 t ht).trans (v.2 t ht).symm
  · have r (w : M.obj) : liveBit M w b k e j ↔ M.mem j.v w :=
      ⟨fun l => l.elim (fun ⟨t,ht,he,_⟩ => (q ⟨t,ht,he⟩).elim) And.right,
       fun l => .inr ⟨q,l⟩⟩
    exact (r x).symm.trans ((pack_read h a hj).trans (r y))

theorem pack_inj (h : pack M x b k m e = pack M y b k m l)
    (ux : M.sub x (plus k m).v) (uy : M.sub y (plus k m).v)
    (u : matched M L b k (plus k m) e x)
    (v : matched M L b k (plus k m) l y) : x = y := by
  obtain rfl := anti (pack_le h.symm v) (pack_le h u)
  apply M.ext; intro z; constructor
  · intro hz
    obtain ⟨j,rfl,lt⟩ := nat_covered ux hz
    exact (unpack_bit h u v j lt).mp hz
  · intro hz
    obtain ⟨j,rfl,lt⟩ := nat_covered uy hz
    exact (unpack_bit h u v j lt).mpr hz

theorem cover_budget (L : M.obj) (b k : N M) : budget M (cover M L b k) k := by
  intro m
  let n := plus k m
  let g := fun w => pack M w b k m (witnessAt M L b k n w)
  have d : V (base M) g := packV _ _ _ (V.root _) (witnessV _ _ _ _ (V.root _))
  let f := graphOn M (M.power n.v) g
  have e (w) (hw : seen M (cover M L b k) w n) : read M f w = g w :=
    rd_graph d ((M.power_spec _ _).mpr hw.1)
  refine ⟨f,fun w hw => ?_,fun w t hw ht h => ?_⟩
  · rw [e _ hw]; exact fun _ u => ((pack_mem _).mp u).1
  · rw [e _ hw,e _ ht] at h
    exact pack_inj h hw.1 ht.1 (witness_spec hw) (witness_spec ht)

theorem avoid_list (L : M.obj) (b : N M) :
    Fair M fun z => ∀ e : N M, read M L e.v ≠ (row M z b).v := by
  intro k
  refine ⟨_,cover_budget L b k,fun z hz => ?_⟩
  exact Classical.byContradiction fun hn => hz fun e he => hn (cover_hits k z e he)
end Slots
end IU881

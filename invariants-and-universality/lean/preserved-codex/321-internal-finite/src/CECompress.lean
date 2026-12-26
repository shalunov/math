import CEProfile
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {w v w' v' R : M.obj}

theorem compact_bit (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (e : R = joint M n.v m.v w v) (r i : M.obj) (h : M.mem i (pcs M n.v m.v)) :
    M.mem (profile M R i) (col M (slots M n.v m.v R) (compact M n.v m.v R w v) r) ↔
    M.mem (snd M i) (sel M i (col M n.v w r) (col M m.v v r)) := by
  rw [mem_col,read_compact n m p q h e,bitSlot h,
    and_iff_right ((mem_slots _ _ _ _).mpr ⟨i,h,rfl⟩)]

theorem smaller (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (p' : Tuple M n.v w') (q' : Tuple M m.v v')
    (e : R = joint M n.v m.v w v) (e' : R = joint M n.v m.v w' v') :
    M.sub (shape M (slots M n.v m.v R) (compact M n.v m.v R w v))
      (shape M (slots M n.v m.v R) (compact M n.v m.v R w' v')) := by
  let D := slots M n.v m.v R
  let t := compact M n.v m.v R w v
  let t' := compact M n.v m.v R w' v'
  let Y := shape M D t'
  let test := fun a b => ∃ c, M.mem c Y ∧ ∀ i, M.mem i (pcs M n.v m.v) →
    (M.mem (profile M R i) c ↔ M.mem (snd M i) (sel M i a b))
  let U := rel M (M.power n.v) (M.power m.v) test
  have atU (a b) : M.atPair U a b ↔ M.mem a (M.power n.v) ∧ M.mem b (M.power m.v) ∧ test a b :=
    at_rel _ _ _ _ (by unfold test; pf)
  have h := in_shape D t'
  have good : Meets M n.v m.v w' v' U := by
    refine ⟨(atU _ _).mpr ⟨(M.power_spec _ _).mpr (emsub _),(M.power_spec _ _).mpr (emsub _),
        M.empty,h.1,?_⟩,
      (atU _ _).mpr ⟨(M.power_spec _ _).mpr (subrefl _),(M.power_spec _ _).mpr (subrefl _),
        D,h.2.1,?_⟩,?_,?_⟩
    · intro i _; simp [sel,M.empty_spec]
    · intro i hi
      have d : M.mem (profile M R i) D := (mem_slots _ _ _ _).mpr ⟨i,hi,rfl⟩
      apply iff_of_true d
      rcases (mem_pcs _ _ _).mp hi with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [sel,one_ne] <;> assumption
    · intro a b c d u t
      obtain ⟨a',b',x,hx,f⟩ := (atU _ _).mp u
      obtain ⟨y,hy,g⟩ := ((atU _ _).mp t).2.2
      apply (atU _ _).mpr
      refine ⟨(M.power_spec _ _).mpr (subtrans (cap_sub _ _) ((M.power_spec _ _).mp a')),
        (M.power_spec _ _).mpr (subtrans (cap_sub _ _) ((M.power_spec _ _).mp b')),
        _,h.2.2.1 _ _ hx hy,?_⟩
      intro i hi; rw [mem_cap,f _ hi,g _ hi]; unfold sel; split <;> rw [mem_cap]
    · intro r hr
      exact (atU _ _).mpr ⟨(M.power_spec _ _).mpr (col_sub _ _ _),
        (M.power_spec _ _).mpr (col_sub _ _ _),_,h.2.2.2 _ hr,compact_bit n m p' q' e' r⟩
  have target : Contains M D t Y := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro r hr
    have k := (in_joint n.v m.v w v).2.2.2 _ hr
    rw [← e,e'] at k
    obtain ⟨c,hc,hk⟩ := ((atU _ _).mp (((mem_joint _ _ _ _ _).mp k).2 U good)).2.2
    have eq : col M D t r = c := by
      apply M.ext; intro a
      by_cases ha : M.mem a D
      · obtain ⟨i,hi,rfl⟩ := (mem_slots _ _ _ _).mp ha
        exact (compact_bit n m p q e _ _ hi).trans (hk i hi).symm
      · exact ⟨fun u => (ha (col_sub _ _ _ a u)).elim,
          fun u => (ha (((mem_shape _ _ _).mp hc).1 a u)).elim⟩
    rwa [eq]
  exact fun _ k => ((mem_shape _ _ _).mp k).2 Y target

theorem compact_shape (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (p' : Tuple M n.v w') (q' : Tuple M m.v v')
    (e : R = joint M n.v m.v w v) (e' : R = joint M n.v m.v w' v') :
    shape M (slots M n.v m.v R) (compact M n.v m.v R w v) =
      shape M (slots M n.v m.v R) (compact M n.v m.v R w' v') :=
  subeq (smaller n m p q p' q' e e') (smaller n m p' q' p q e' e)

def unpack (M : Model.{u}) (n R side t : M.obj) :=
  graph M n fun i => read M t (profile M R (M.ordered side i))

theorem graph_congr (a : M.obj) {p q : M.obj → M.obj} (dp : V (base M) p) (dq : V (base M) q)
    (e : ∀ x, M.mem x a → p x = q x) : graph M a p = graph M a q := by
  apply M.ext; intro z
  unfold graph
  rw [mem_img _ ((V.root M).ord dp),mem_img _ ((V.root M).ord dq)]
  exact exists_congr fun x => and_congr_right fun hx => by rw [e x hx]

theorem unpack_both (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (e : R = joint M n.v m.v w v) (f : M.obj) :
    let y := liftTuple M f (slots M n.v m.v R) (compact M n.v m.v R w v)
    unpack M n.v R M.empty y = liftTuple M f n.v w ∧
    unpack M m.v R M.one y = liftTuple M f m.v v := by
  let t := compact M n.v m.v R w v
  have h (i) (hi : M.mem i (pcs M n.v m.v)) :
      read M (liftTuple M f (slots M n.v m.v R) t) (profile M R i) = read M f (slot M w v i) := by
    have d : V (base M) (fun z => read M f (read M t z)) := by pf
    rw [liftTuple,read_graph d ((mem_slots _ _ _ _).mpr ⟨i,hi,rfl⟩)]
    unfold t; rw [read_compact n m p q hi e]
  constructor
  · apply graph_congr _ (by pf) (by pf); intro i hi
    simpa only [slot,sel,fst_ord,snd_ord,ite_true] using
      h _ ((mem_pcs _ _ _).mpr (.inl ⟨i,hi,rfl⟩))
  · apply graph_congr _ (by pf) (by pf); intro i hi
    simpa only [slot,sel,fst_ord,snd_ord,ite_eq_right (one_ne M)] using
      h _ ((mem_pcs _ _ _).mpr (.inr ⟨i,hi,rfl⟩))

end CE321

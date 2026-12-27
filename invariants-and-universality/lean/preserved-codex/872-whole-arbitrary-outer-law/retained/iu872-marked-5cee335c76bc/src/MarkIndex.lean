import MarkTag
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- U evaluates actual oracle programs. J chooses the first program reading
the child from the parent, on exactly those pairs where this is possible. -/
structure MarkIndex (U J : V) : Prop where
  det : ∀ r s t i, M.App U (M.op i r) s → M.App U (M.op i r) t → s = t
  typed : ∀ r s i, M.App J (M.op r s) i → M.E r h.tape ∧ M.E s h.tape ∧ M.E i M.N
  unique : ∀ r s i j, M.App J (M.op r s) i → M.App J (M.op r s) j → i = j
  least : ∀ r s i, M.App J (M.op r s) i → M.App U (M.op i r) s ∧
    ∀ j, M.E j i → ¬ M.App U (M.op j r) s
  domain : ∀ r s, M.E r h.tape → M.E s h.tape →
    ((∃ i, M.App J (M.op r s) i) ↔ h.TuringLe s r)
  use_bit : ∀ i r s k v, M.App U (M.op i r) s → M.App s k v →
    ∃ m, M.E m M.N ∧ ∀ r', M.E r' h.tape → M.Same m r r' →
      ∃ s', M.App U (M.op i r') s' ∧ M.App s' k v

theorem mark_index : ∃ U J, h.MarkIndex U J := by
  obtain ⟨U,typ,det,all,_,use⟩ := h.uniform_programs
  let p := fun x i => ∃ r s, x = M.op r s ∧ M.App U (M.op i r) s
  obtain ⟨A,ae⟩ := h.sep (h.prod h.tape h.tape) (fun x => ∃ i, M.E i M.N ∧ p x i)
    (by unfold p; zf_form)
  obtain ⟨J,fj,e⟩ := h.least_map A p (by unfold p; zf_form)
    (fun x hx => ((ae _).mp hx).2)
  have test (r s i) : p (M.op r s) i ↔ M.App U (M.op i r) s := by
    constructor
    · rintro ⟨r',s',eq,v⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
      exact v
    · exact fun v => ⟨r,s,rfl,v⟩
  have least (r s i) (w : M.App J (M.op r s) i) :
      M.App U (M.op i r) s ∧ ∀ j, M.E j i → ¬ M.App U (M.op j r) s := by
    have a := e _ _ w
    exact ⟨(test _ _ _).mp a.1,fun j hj v => a.2 _ hj ((test _ _ _).mpr v)⟩
  refine ⟨U,J,fun _ _ _ _ => det _ _ _ _,?_,fun _ _ _ _ => h.app_unique fj,least,?_,use⟩
  · intro r s i a
    obtain ⟨hx,hi⟩ := h.app_mem fj a
    obtain ⟨hr,hs⟩ := h.op_mem.mp ((ae _).mp hx).1
    exact ⟨hr,hs,hi⟩
  · intro r s hr hs
    constructor
    · rintro ⟨i,w⟩
      exact (typ _ _ _ (least _ _ _ w).1).2.2.2
    · intro t
      obtain ⟨i,c⟩ := all _ hr _ (h.partial_tape hs) t
      obtain ⟨j,_,w,_⟩ := fj.2 _ ((ae _).mpr ⟨h.op_mem.mpr ⟨hr,hs⟩,
        i,(typ _ _ _ c).1,(test _ _ _).mpr c⟩)
      exact ⟨j,w⟩

/-- On a parent fiber, specifying the child and specifying its least
alternative are exactly equivalent, with no almost-sure qualification. -/
theorem mark_index_eq (a : h.MarkIndex U J)
    (c : M.App J (M.op r s) i) (d : M.App J (M.op r t) j) : i = j ↔ s = t := by
  constructor
  · rintro rfl
    exact a.det _ _ _ _ (a.least _ _ _ c).1 (a.least _ _ _ d).1
  · rintro rfl
    exact a.unique _ _ _ _ c d

/-- Arbitrarily long internal target prefixes are read from bounded
parent prefixes on each piece with fixed program. -/
theorem mark_index_prefix (a : h.MarkIndex U J) (c : M.App J (M.op r s) i)
    (hn : M.E n M.N) : ∃ m, M.E m M.N ∧ ∀ r' s', M.App J (M.op r' s') i →
      M.Same m r r' → M.Same n s s' := by
  let p := fun l => ∃ m, M.E m M.N ∧ ∀ r' s', M.App J (M.op r' s') i →
    M.Same m r r' → M.Same l s s'
  refine h.nat_ind p (by unfold p Same; zf_form)
    ⟨_,h.ind.1,fun _ _ _ _ _ e => (h.empty e).elim⟩ ?_ hn
  rintro l hl ⟨m,hm,w⟩
  obtain ⟨v,_,lv,_⟩ := (h.space_iff.mp (a.typed _ _ _ c).2.1).2 _ hl
  obtain ⟨k,hk,f⟩ := a.use_bit _ _ _ _ _ (a.least _ _ _ c).1 lv
  have mx : ∃ b, M.E b M.N ∧ M.Sub m b ∧ M.Sub k b := by
    rcases h.compare_nat hm hk with e|e
    · exact ⟨k,hk,(h.nat_props hk).2 _ e,fun _ u => u⟩
    rcases h.succ.mp e with e|e
    · exact ⟨m,hm,fun _ u => u,(h.nat_props hm).2 _ e⟩
    · exact ⟨m,hm,fun _ u => u,e ▸ fun _ u => u⟩
  obtain ⟨b,hb,mb,kb⟩ := mx
  refine ⟨b,hb,?_⟩
  intro r' s' d eq j hj
  rcases h.succ.mp hj with jl|jl
  · exact w _ _ d (fun y hy => eq y (mb _ hy)) j jl
  subst j
  obtain ⟨t,rt,tv⟩ := f r' (a.typed _ _ _ d).1 (fun y hy => eq y (kb _ hy))
  obtain rfl := a.det _ _ _ _ rt (a.least _ _ _ d).1
  intro z
  constructor
  · intro u
    rw [h.app_unique (h.space_iff.mp (a.typed _ _ _ c).2.1) u lv]
    exact tv
  · intro u
    rw [h.app_unique (h.space_iff.mp (a.typed _ _ _ d).2.1) u tv]
    exact lv

end
end IU872.ZF.Ops.Model

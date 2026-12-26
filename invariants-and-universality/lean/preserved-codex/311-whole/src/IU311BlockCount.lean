import IU311CellLaw
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {s t : M.obj}

theorem xh_cut (hs : Xh M s) (sub : M.sub t s) : Xh M t := by
  obtain ⟨p,hp,h⟩ := hs
  obtain ⟨q,hq,e⟩ := map_exists M.omega
    (f:=fun i => if M.mem (read M p i) t then read M p i else blank M)
    (by apply V.ite <;> obj311)
  refine ⟨q,⟨hq,fun i hi => ?_⟩,fun x => ?_⟩
  · rw [e _ hi]
    split
    · exact hp.2 _ hi
    · exact (letter_iff _ _).mpr (.inr rfl)
  constructor
  · intro hx
    obtain ⟨hc,i,he⟩ := (h x).mp (sub _ hx)
    exact ⟨hc,i,by rw [e _ i.ok,he,ite_eq_left hx]⟩
  · rintro ⟨hc,i,rfl⟩
    rw [e _ i.ok] at hc ⊢
    split
    · assumption
    · rename_i no
      rw [ite_eq_right no] at hc
      exact (blank_invalid M hc).elim

theorem win_xh (hs : Win M s) : Xh M s := by
  obtain ⟨n,p,h⟩ := finite_roster hs.1
  obtain ⟨q,hq,e⟩ := map_exists M.omega
    (f:=fun i => if M.mem i n.v then read M p i else blank M)
    (by apply V.ite <;> obj311)
  refine ⟨q,⟨hq,fun i hi => ?_⟩,fun x => ?_⟩
  · rw [e _ hi,letter_iff]
    split
    · rename_i h'
      exact .inl (hs.2 _ ((h.range _).mpr ⟨_,h',rfl⟩))
    · exact .inr rfl
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := (h.range x).mp hx
    have ok := bounded_nat n _ hi
    exact ⟨hs.2 _ hx,⟨i,ok⟩,by rw [e _ ok,ite_eq_left hi,he]⟩
  · rintro ⟨hc,i,rfl⟩
    rw [e _ i.ok] at hc ⊢
    split
    · rename_i h'
      exact (h.range _).mpr ⟨_,h',rfl⟩
    · rename_i no
      rw [ite_eq_right no] at hc
      exact (blank_invalid M hc).elim

/-- Select the least index in one fixed padded enumeration for each
nonempty, disjoint slice. Only the model's least-number principle is used. -/
theorem disjoint_slices (hs : Xh M s) (R : M.obj → M.obj → Prop)
    (dr : D (base M).up (fun p => R p.1 p.2))
    (nonempty : ∀ k : N M, ∃ w, M.mem w s ∧ R k.v w)
    (separate : ∀ i j w, M.mem i M.omega → M.mem j M.omega → R i w → R j w → i = j) :
    X M s := by
  refine ⟨hs,?_⟩
  obtain ⟨p,_,hp⟩ := hs
  let W (i : M.obj) (j : N M) := M.mem (read M p j.v) s ∧ R i (read M p j.v)
  have dw {Γ : Type u} {A : Ctx M Γ} {i : Γ → M.obj} {j : Γ → N M}
      (hi : V A i) (hj : Num A j) : D A (fun t => W (i t) (j t)) :=
    (((V.const p).rd hj.v).mem (V.const s)).and (applyDef2 dr hi ((V.const p).rd hj.v))
  let find (i : M.obj) := pick (0 : N M) (Machine.Smallest (W i))
  have defn : Num (base M) find := by
    unfold find Machine.Smallest
    apply Num.pick
    repeat' first | with_reducible apply dw | step311
  have ok (i) (hi : M.mem i M.omega) : W i (find i) := by
    obtain ⟨w,hw,hit⟩ := nonempty ⟨i,hi⟩
    obtain ⟨_,j,rfl⟩ := (hp w).mp hw
    obtain ⟨l,hl⟩ := Machine.least (P:=W i) (dw (V.const _) (Num.norm (V.root M))) ⟨j,hw,hit⟩
    have eq : find i = l := pick_spec hl fun _ hk => hk.eq hl
    rw [eq]
    exact hl.1
  obtain ⟨f,hf,he⟩ := map_exists M.omega ((V.const p).rd defn.v)
  have spec (i) (hi : M.mem i M.omega) : M.mem (read M f i) s ∧ R i (read M f i) := by
    rw [he _ hi]
    exact ok i hi
  refine ⟨f,hf,fun i j hi hj e => separate i j _ hi hj (spec i hi).2 ?_,fun i hi => (spec i hi).1⟩
  rw [e]
  exact (spec _ hj).2

end IU311Internal

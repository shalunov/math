import IU311InternalUnite

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

theorem trans_initial_segment {a C : M.obj} (ha : M.Ordinal a)
    (hc : M.isTrans C) (hsub : M.sub C a) : C = a ∨ M.mem C a := by
  by_cases no : M.sub a C
  · exact .inl (M.ext _ _ fun z => ⟨hsub z,no z⟩)
  · have found : ∃ x, M.mem x a ∧ ¬ M.mem x C := Classical.byContradiction fun h =>
      no (fun x hx => Classical.byContradiction fun not => h ⟨x,hx,not⟩)
    obtain ⟨bad,bd⟩ := sep a (p:=fun x => ¬ M.mem x C) (by obj311)
    obtain ⟨w,hw,cond⟩ := found
    have ne : bad ≠ M.empty := fun h => M.empty_spec w (h ▸ (bd w).mpr ⟨hw,cond⟩)
    obtain ⟨z,hz,min⟩ := M.foundation bad ne
    obtain ⟨za,zc⟩ := (bd z).mp hz
    have eq : C = z := by
      apply M.ext
      intro w
      constructor
      · intro wc
        rcases ha.2.2 w z (hsub w wc) za with same | below | above
        · exact (zc (same ▸ wc)).elim
        · exact below
        · exact (zc (hc w wc z above)).elim
      · intro wz
        apply Classical.byContradiction
        intro nw
        exact min w wz ((bd w).mpr ⟨ha.1 z za w wz,nw⟩)
    exact .inr (eq.symm ▸ za)

theorem internal_ord_compare {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  obtain ⟨C,he⟩ := sep a (p:=fun x => M.mem x b) (by obj311)
  have tr : M.isTrans C := fun x hx y hy => (he y).mpr
    ⟨ha.1 x ((he x).mp hx).1 y hy,hb.1 x ((he x).mp hx).2 y hy⟩
  rcases trans_initial_segment ha tr (fun x hx => ((he x).mp hx).1) with l | l
  · subst a
    rcases trans_initial_segment hb tr (fun x hx => ((he x).mp hx).2) with r | r
    · exact .inl r
    · exact .inr (.inl r)
  · rcases trans_initial_segment hb tr (fun x hx => ((he x).mp hx).2) with r | r
    · subst b; exact .inr (.inr l)
    · exact (no_self M C ((he C).mpr ⟨l,r⟩)).elim

theorem mem_is_ordinal {x a : M.obj} (ha : M.Ordinal a) (hx : M.mem x a) : M.Ordinal x :=
  ⟨ha.2.1 _ hx,fun _y hy => ha.2.1 _ (ha.1 _ hx _ hy),
    fun y z hy hz => ha.2.2 y z (ha.1 _ hx _ hy) (ha.1 _ hx _ hz)⟩

theorem empty_is_ordinal (M : Model.{u}) : M.Ordinal M.empty :=
  ⟨fun y h => (M.empty_spec y h).elim,fun y h => (M.empty_spec y h).elim,
    fun y _ h => (M.empty_spec y h).elim⟩

theorem ordinal_succ {a : M.obj} (ha : M.Ordinal a) : M.Ordinal (M.succ a) := by
  have sub (x) (hx : M.mem x a) := (in_succ_ordinal M a x).mpr (.inl hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    rcases (in_succ_ordinal M a x).mp hx with h | rfl
    · exact sub y (ha.1 x h y hy)
    · exact sub y hy
  · intro x hx
    rcases (in_succ_ordinal M a x).mp hx with h | rfl
    · exact ha.2.1 x h
    · exact ha.1
  · intro x y hx hy
    rcases (in_succ_ordinal M a x).mp hx with h | e
    · rcases (in_succ_ordinal M a y).mp hy with k | t
      · exact ha.2.2 x y h k
      · exact .inr (.inl (t.symm ▸ h))
    · rcases (in_succ_ordinal M a y).mp hy with k | t
      · exact .inr (.inr (e.symm ▸ k))
      · exact .inl (e.trans t.symm)

theorem union_ordinals {S : M.obj} (h : ∀ x, M.mem x S → M.Ordinal x) : M.Ordinal (M.sUnion S) := by
  have memOrd (x) (hx : M.mem x (M.sUnion S)) : M.Ordinal x := by
    obtain ⟨j,hj,hxj⟩ := (M.union_spec _ _).mp hx
    exact mem_is_ordinal (h j hj) hxj
  refine ⟨?_,fun x hx => (memOrd x hx).1,fun x y hx hy => internal_ord_compare (memOrd x hx) (memOrd y hy)⟩
  intro x hx y hy
  obtain ⟨j,hj,hxj⟩ := (M.union_spec _ _).mp hx
  exact (M.union_spec _ _).mpr ⟨j,hj,(h j hj).1 x hxj y hy⟩

theorem bound_ordinals {S : M.obj} (h : ∀ x, M.mem x S → M.Ordinal x) :
    ∃ I, M.Ordinal I ∧ M.sub S I := by
  have ho := union_ordinals h
  refine ⟨_,ordinal_succ ho,fun z hz => ?_⟩
  have sub : M.sub z (M.sUnion S) := fun t ht => (M.union_spec _ _).mpr ⟨z,hz,ht⟩
  exact (in_succ_ordinal _ _ _).mpr ((trans_initial_segment ho (h z hz).1 sub).elim .inr .inl)

theorem same_ordinal_reply {d u f : M.obj} (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    {g r s : M.obj} (hr : Residual M d u (fun x => read M g x = r))
    (hs : Residual M d u (fun x => read M g x = s)) : r = s := by
  obtain ⟨_,_,_,h,k⟩ := meet_two (marked_category_of_AD ad hm fi toN) (whole_patch hm) hr hs
  exact h.symm.trans k

/-- A definable ordinal-valued observation of one rich internal
board, invariant under same-stream swaps, has an actual generic value. -/
theorem ordinal_board_constant {d layout f g : M.obj}
    (ad : AD M) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (hr : Rich M d layout)
    (ord : ∀ x, ArrayOn M d x → M.Ordinal (read M g x))
    (invar : ∀ s, Swap M d M.empty layout s → ∀ x, Fits M d M.empty x →
      read M g (move M d s x) = read M g x) :
    ∃ o, M.Ordinal o ∧ Residual M d M.empty (fun x => read M g x = o) := by
  obtain ⟨S,hs⟩ := IU823FO.replace (Boards M d) (f:=read M g) (by obj311)
  obtain ⟨I,oi,sub⟩ := bound_ordinals (S:=S) (fun o ho => by
    obtain ⟨x,hx,rfl⟩ := (hs o).mp ho
    exact ord x ((mem_boards _ _).mp hx))
  have range (x) (hx : ArrayOn M d x) : M.mem (read M g x) I :=
    sub _ ((hs _).mpr ⟨x,(mem_boards _ _).mpr hx,rfl⟩)
  let mark := empty_mark M d
  let cat := marked_category_of_AD ad mark fi toN
  let bp := marked_bp_of_AD ad mark fi toN
  apply Classical.byContradiction
  intro no
  let cell (i : M.obj) := cut M (Boards M d) (fun x => read M g x = i)
  have dcell : V (base M) cell := by
    unfold cell
    obj311
  obtain ⟨F,hasF,rf⟩ := map_exists I dcell
  have spec (i) (hi : M.mem i I) (x) (hx : ArrayOn M d x) :
      M.mem x (read M F i) ↔ read M g x = i := by
    rw [rf i hi]
    exact (mem_cut _ (by obj311) _).trans (and_iff_right ((mem_boards _ _).mpr hx))
  have each (i) (hi : M.mem i I) : Residual M d M.empty (fun x => ¬ M.mem x (read M F i)) := by
    have de : D (base M) (fun x => read M g x = i) := by obj311
    rcases zero_one cat (movable mark hr) (bp _ de) (bp _ de.neg)
      (fun s sw x hx e => (invar s sw x hx).trans e) with yes | never
    · exact (no ⟨i,mem_is_ordinal oi hi,yes⟩).elim
    · exact never.mono fun x hx n => fun he => n ((spec i hi x hx.1).mp he)
  have avoid := internal_Unite ad fi toN oi F hasF each
  obtain ⟨x,hx,_,h,_⟩ := meet_two cat (whole_patch mark) avoid (plain (P:=fun _ => True) (fun _ _ => trivial))
  have rx := range x hx.1
  exact h _ rx ((spec _ rx x hx.1).mpr rfl)

theorem observed_ordinal_constant {d layout f n H : M.obj}
    (ad : AD M) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) (hr : Rich M d layout)
    (h : ∀ t, Input M n t → M.Ordinal (read M H t)) :
    ∃ o, M.Ordinal o ∧ Residual M d M.empty (fun x => observed M n H d layout x = o) := by
  obtain ⟨g,_,e⟩ := map_exists (Boards M d) (vObserved (V.const n) (V.const H) (V.const d)
    (V.const layout) (V.root M))
  have gn x (hx : ArrayOn M d x) : read M g x = observed M n H d layout x :=
    e x ((mem_boards _ _).mpr hx)
  have ord x (hx : ArrayOn M d x) : M.Ordinal (read M g x) := by
    rw [gn x hx,observed]
    split
    · exact h _ (by assumption)
    · exact empty_is_ordinal M
  obtain ⟨o,oo,ro⟩ := ordinal_board_constant ad fi toN hr ord (fun s sw x xh => by
    rw [gn _ (sw.fits xh).1,gn _ xh.1,sw.invariant xh n H])
  exact ⟨o,oo,ro.mono fun x hx h' => (gn x hx.1).symm.trans h'⟩

def GenericReply (M : Model.{u}) (d n H layout o : M.obj) :=
  M.Ordinal o ∧ Residual M d M.empty (fun x => observed M n H d layout x = o)

theorem dGenericReply {Γ : Type u} {A : Ctx M Γ} {d n H layout o : Γ → M.obj}
    (hd : V A d) (hn : V A n) (hH : V A H) (hl : V A layout) (ho : V A o) :
    D A (fun a => GenericReply M (d a) (n a) (H a) (layout a) (o a)) := by
  unfold GenericReply
  apply D.and
  · unfold Sets.Ordinal Sets.isTrans Sets.sub
    obj311
  · apply dResidual hd (V.const _)
    exact (vObserved hn.up hH.up hd.up hl.up (V.last A)).eq ho.up

/-- The actual whole well-ordered family of ordinal observations with
one physical board and layout objects supplied for its shapes.
The output table and residual roster are internal to the same model. -/
theorem simultaneous_ordinal_on_board {d f I Nmaps Ops Layouts : M.obj}
    (ad : AD M) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (hI : M.Ordinal I) (rich : ∀ i, M.mem i I → Rich M d (read M Layouts i))
    (hops : ∀ i, M.mem i I → ∀ t, Input M (read M Nmaps i) t → M.Ordinal (read M (read M Ops i) t)) :
    ∃ out, On M I out ∧ (∀ i, M.mem i I → M.Ordinal (read M out i)) ∧
      Residual M d M.empty (fun x => ∀ i, M.mem i I →
        observed M (read M Nmaps i) (read M Ops i) d (read M Layouts i) x = read M out i) := by
  let rep (i o : M.obj) := GenericReply M d (read M Nmaps i) (read M Ops i) (read M Layouts i) o
  have e (i) (hi : M.mem i I) : ∃ o, rep i o :=
    observed_ordinal_constant ad fi toN (rich i hi) (hops i hi)
  let cat := marked_category_of_AD ad (empty_mark M d) fi toN
  have uniq (i o p) (h : rep i o) (k : rep i p) : o = p := by
    obtain ⟨_,_,_,e,f⟩ := meet_two cat (whole_patch (empty_mark M d)) h.2 k.2
    exact e.symm.trans f
  let value (i : M.obj) := pick M.empty (rep i)
  have hv : V (base M) value := by
    unfold value rep
    apply V.pick (V.const _)
    exact dGenericReply (V.const _) ((V.const _).rd (V.root M)).up
      ((V.const _).rd (V.root M)).up ((V.const _).rd (V.root M)).up (V.last _)
  obtain ⟨out,hout,isValue⟩ := map_exists I hv
  have h (i) (hi : M.mem i I) : rep i (read M out i) := by
    obtain ⟨v,vh⟩ := e i hi
    rw [isValue i hi,show value i = v from pick_spec vh (fun p hp => uniq i p v hp vh)]
    exact vh
  let Q (i x : M.obj) := observed M (read M Nmaps i) (read M Ops i) d (read M Layouts i) x = read M out i
  let Bad (i : M.obj) := cut M (Boards M d) (fun x => ¬ Q i x)
  have dQ : D (base M).up (fun s => Q s.1 s.2) := by
    unfold Q
    apply V.eq
    · apply vObserved <;> obj311
    · obj311
  have badD : V (base M) Bad := vCut (V.const _) dQ.neg
  obtain ⟨F,fo,ff⟩ := map_exists I badD
  have spec (i) (hi : M.mem i I) (x) (hx : Fits M d M.empty x) :
      M.mem x (read M F i) ↔ ¬ Q i x := by
    rw [ff i hi]
    exact (mem_cut _ (by
      unfold Q
      apply D.neg
      apply V.eq
      · apply vObserved <;> obj311
      · obj311) _).trans (and_iff_right ((mem_boards _ _).mpr hx.1))
  have each (i) (hi : M.mem i I) : Residual M d M.empty (fun x => ¬ M.mem x (read M F i)) :=
    (h i hi).2.mono fun x hx q => fun f => (spec i hi x hx).mp f q
  exact ⟨out,hout,fun i hi => (h i hi).1,(internal_Unite ad fi toN hI F fo each).mono
    fun x hx good i hi => Classical.byContradiction fun nt => good i hi ((spec i hi x hx).mpr nt)⟩

end IU311Internal

#print axioms IU311Internal.observed_ordinal_constant
#print axioms IU311Internal.simultaneous_ordinal_on_board

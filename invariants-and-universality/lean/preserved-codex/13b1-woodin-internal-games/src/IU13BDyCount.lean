import IU13BDyClosed

/-! Internal countability of the eventually constant tapes and Borel corrections. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem eventual_set (M : ZFCModel.{u}) : ∃ E, M.AtMost E M.omega ∧
    ∀ x, M.mem x E ↔ real M x ∧ Eventually M M.omega x := by
  obtain ⟨E,z⟩ := M.cut (M.power M.omega) (M.env M.omega)
    (fun a => Eventually M (a 1) (a 0)) (by unfold Eventually; int16410)
  change ∀ x, M.mem x E ↔ real M x ∧ Eventually M M.omega x at z
  obtain ⟨D,md,h⟩ := short_reals M
  obtain ⟨R,p'⟩ := M.relate D (M.power M.omega) (M.env M.omega)
    (fun a => ∀ i, M.mem i (a 1) ↔ M.mem i (a 2) ∧ ¬ M.mem i (a 0)) (by int16410)
  change M.Rel D (M.power M.omega) R (fun y x =>
    ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ¬ M.mem i y) at p'
  obtain ⟨C,mc,r'⟩ := small_image p' md (fun _ _ _ _ _ _ a' b' =>
    M.laws.ext _ _ fun i => (a' i).trans (b' i).symm)
  obtain ⟨A,ma,q'⟩ := join_small md mc
  refine ⟨E,ZFCModel.trans (sub_bound ?_) ma,z⟩
  intro x hx
  obtain ⟨m,i,hi,k⟩ := (z _).mp hx
  have low (j) (hj : M.mem j M.omega) (no : ¬ M.mem i j) : M.mem j (M.succ i) := by
    apply (M.mem_succ _ _).mpr
    rcases M.omega_ord.2.2 _ _ hj hi with e|e|e
    · exact .inr e
    · exact .inl e
    · exact (no e).elim
  have si := M.laws.infinity.1.2 _ hi
  apply (q' _).mpr
  rcases k with k|k
  · obtain ⟨U,w⟩ := difference (M := M) M.omega x
    refine .inr ((r' _).mpr ⟨m,U,(h _).mpr ⟨_,si,?_⟩,?_⟩)
    · intro j hj
      obtain ⟨n,n'⟩ := (w _).mp hj
      exact low _ n (fun l => n' (k _ n l))
    · intro j
      exact ⟨fun a' => ⟨(M.laws.power_spec _ _).mp m _ a',fun b' => ((w _).mp b').2 a'⟩,
        fun a' => Classical.byContradiction fun b' => a'.2 ((w _).mpr ⟨a'.1,b'⟩)⟩
  · refine .inl ((h _).mpr ⟨_,si,?_⟩)
    intro j hj
    have n := (M.laws.power_spec _ _).mp m _ hj
    exact low _ n (fun l => k _ n l hj)

theorem count_union (b' : SigmaOn M I B) (h : M.AtMost D M.omega) (d : M.sub D B) :
    ∃ U, M.mem U B ∧ ∀ x, M.mem x U ↔ ∃ V, M.mem V D ∧ M.mem x V := by
  by_cases ne : ∃ V, M.mem V D
  · obtain ⟨f,m,n⟩ := onto_of_small h ne
    obtain ⟨U,u',v'⟩ := b'.union f ⟨m.1,fun _ t' => ⟨d _ (m.2 _ t').1,(m.2 _ t').2⟩⟩
    refine ⟨U,u',fun x => (v' _).trans ?_⟩
    constructor
    · rintro ⟨i,hi,k'⟩
      exact ⟨_,(m.2 _ hi).1,k'⟩
    · rintro ⟨V,hv,k'⟩
      obtain ⟨i,hi,rfl⟩ := n _ hv
      exact ⟨_,hi,k'⟩
  exact ⟨M.empty,b'.empty,fun _ =>
    ⟨fun h' => (M.laws.empty_spec _ h').elim,fun ⟨_,k,_⟩ => (ne ⟨_,k⟩).elim⟩⟩

theorem relative_closed (sp : Subspace M I t r) (c : Closed M Y t D) (a' : M.sub I Y)
    (d : M.sub D I) : Closed M I r D := by
  obtain ⟨U,u',v'⟩ := c.2
  obtain ⟨V,w,q'⟩ := sub_part sp u'
  exact ⟨d,V,w,fun _ => (q' _).trans (and_congr_right fun hx =>
    (v' _).trans ⟨And.right,fun h' => ⟨a' _ hx,h'⟩⟩)⟩

theorem singleton_closed (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (m : M.mem x L.X) : Closed M L.X t (M.singleton x) := by
  have h (y) : M.mem y (M.singleton x) ↔ y = x :=
    (M.laws.pair_spec _ _ _).trans ⟨fun k => k.elim id id,Or.inl⟩
  refine closed_of_local l top (fun _ y => ((h _).mp y).symm ▸ m) ?_
  intro y my no
  obtain ⟨U,V,k,_,a',b',d⟩ := split l top my m (fun e => no ((h _).mpr e))
  exact ⟨U,k,a',fun _ n p' => d _ n (((h _).mp p').symm ▸ b')⟩

theorem small_borel (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b' : Generated M I r B) (s : M.sub I L.X)
    (d : M.sub D I) (k : M.AtMost D M.omega) : M.mem D B := by
  obtain ⟨R,h⟩ := M.relate D B (M.env B)
    (fun a => a 1 = M.pair (a 0) (a 0)) (by sets16410)
  change M.Rel D B R (fun x V => V = M.singleton x) at h
  obtain ⟨A,ma,q'⟩ := small_image h k (fun _ _ _ _ _ _ u' v' => u'.trans v'.symm)
  obtain ⟨U,n,p'⟩ := count_union b'.sigma ma (fun _ y => ((q' _).mp y).1)
  have eq : U = D := by
    apply M.laws.ext
    intro x
    rw [p']
    constructor
    · rintro ⟨V,v',m⟩
      obtain ⟨_,y,hy,rfl⟩ := (q' _).mp v'
      have e : x = y := ((M.laws.pair_spec _ _ _).mp m).elim id id
      exact e.symm ▸ hy
    · intro hx
      have sub : M.sub (M.singleton x) I := by
        intro y hy
        have e : y = x := ((M.laws.pair_spec _ _ _).mp hy).elim id id
        exact e.symm ▸ d _ hx
      have c' := relative_closed sp (singleton_closed l top (s _ (d _ hx))) s sub
      exact ⟨_,(q' _).mpr ⟨closed_borel b' c',_,hx,rfl⟩,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  exact eq ▸ n

end IU13B.ModelBT.Line.Dyad

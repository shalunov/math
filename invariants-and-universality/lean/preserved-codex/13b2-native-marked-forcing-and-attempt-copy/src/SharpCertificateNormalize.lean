import SharpCertificateCoding
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_ambient_ordered_mem_fields {T x y : V.obj} (tr : V.isTrans T)
    (h : V.mem (V.ordered x y) T) : V.mem x T ∧ V.mem y T := by
  have p := tr _ h _ ((V.laws.pair_spec (V.singleton x) (V.pair x y) _).mpr (.inr rfl))
  exact ⟨tr _ p _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ p _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem sharp_identity_certificate (M : Presentation O) {p x : V.obj} (pv : O.valid p) :
    ∃ c, Certificate O c ∧ Triples O c p x x := by
  obtain ⟨U,tr,xU⟩ := ground_transitive_cover V x
  obtain ⟨J,pairs⟩ := sharp_ambient_product V U U
  obtain ⟨c,rc⟩ := V.relate M.carrier J (V.env U)
    (fun s => ∃ a, V.mem a (s 2) ∧ s 1 = V.ordered a a)
    (D.some ((D.atom V 0 6).both (D.orderedEq V 2 0 0)))
  change V.Rel M.carrier J c (fun _ t => ∃ a, V.mem a U ∧ t = V.ordered a a) at rc
  have read (p a b : V.obj) : Triples O c p a b ↔ O.valid p ∧ V.mem a U ∧ a = b := by
    constructor
    · intro h
      obtain ⟨q,t,qp,tj,eq⟩ := rc.1 _ h.2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨d,du,e⟩ := (rc.2 _ _ qp tj).mp h.2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨h.1,du,rfl⟩
    · rintro ⟨pOK,au,rfl⟩
      exact ⟨pOK,(rc.2 _ _ ((M.valid p).mpr pOK) ((pairs _).mpr ⟨a,a,au,au,rfl⟩)).mpr ⟨a,au,rfl⟩⟩
  refine ⟨c,?_,(read _ _ _).mpr ⟨pv,xU,rfl⟩⟩
  intro i a b h
  obtain ⟨_,au,rfl⟩ := (read _ _ _).mp h
  have step : IU11121.Forcing.Forward O (Triples O c) i a a := by
    intro q y qi ent
    have refn : IU11121.Forcing.Refines O q q := ⟨qi.1,qi.1,O.refl q qi.1⟩
    exact ⟨q,y,refn,ent,(read _ _ _).mpr ⟨qi.1,sharp_name_stock_of_transitive tr _ _ _ au ent,rfl⟩⟩
  exact ⟨step,step⟩

theorem sharp_merge_certificate_rows (M : Presentation O)
    {c d p q r x y z : V.obj} (hc : Certificate O c) (hd : Certificate O d)
    (pq : IU11121.Forcing.Refines O p q) (pr : IU11121.Forcing.Refines O p r)
    (xy : Triples O c q x y ∨ Triples O c q y x)
    (yz : Triples O d r y z ∨ Triples O d r z y) :
    ∃ e, Certificate O e ∧ Triples O e p x z := by
  let C := V.sUnion (V.pair c d)
  have incl₁ (w : V.obj) (h : V.mem w c) : V.mem w C :=
    (V.laws.union_spec _ _).mpr ⟨c,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
  have incl₂ (w : V.obj) (h : V.mem w d) : V.mem w C :=
    (V.laws.union_spec _ _).mpr ⟨d,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  have hC : Certificate O C := by
    intro s a b h
    obtain ⟨u,uu,memr⟩ := (V.laws.union_spec _ _).mp h.2
    have lift (g : V.obj) (gg : Certificate O g) (incl : V.sub g C)
        (ht : Triples O g s a b) :=
      (⟨fun q w rw ew => by
          obtain ⟨t,j,rt,ej,hj⟩ := (gg s a b ht).1 q w rw ew
          exact ⟨t,j,rt,ej,hj.1,incl _ hj.2⟩,
        fun q w rw ew => by
          obtain ⟨t,j,rt,ej,hj⟩ := (gg s a b ht).2 q w rw ew
          exact ⟨t,j,rt,ej,hj.1,incl _ hj.2⟩⟩ :
        IU11121.Forcing.Forward O (Triples O C) s a b ∧ IU11121.Forcing.Forward O (Triples O C) s b a)
    rcases (V.laws.pair_spec _ _ _).mp uu with rfl|rfl
    · exact lift _ hc incl₁ ⟨h.1,memr⟩
    · exact lift _ hd incl₂ ⟨h.1,memr⟩
  obtain ⟨U,tr,u⟩ := ground_transitive_cover V (V.ordered x (V.ordered y z))
  obtain ⟨xu,yzU⟩ := sharp_ambient_ordered_mem_fields tr u
  obtain ⟨yu,zu⟩ := sharp_ambient_ordered_mem_fields tr yzU
  obtain ⟨e,eh,re⟩ := sharp_reify_compose_certificate M hC tr
  refine ⟨e,eh,(re _ _ _).mpr ⟨y,⟨q,pq,?_⟩,⟨r,pr,?_⟩⟩⟩
  · exact xy.elim (fun h => .inl ⟨xu,yu,h.1,incl₁ _ h.2⟩)
      (fun h => .inr ⟨yu,xu,h.1,incl₁ _ h.2⟩)
  · exact yz.elim (fun h => .inl ⟨yu,zu,h.1,incl₂ _ h.2⟩)
      (fun h => .inr ⟨zu,yu,h.1,incl₂ _ h.2⟩)

theorem sharp_matches_normalizes (M : Presentation O) {p x y : V.obj}
    (pv : O.valid p) (h : Matches O p x y) :
    ∃ c, Certificate O c ∧ Triples O c p x y := by
  have rp : IU11121.Forcing.Refines O p p := ⟨pv,pv,O.refl p pv⟩
  induction h with
  | same p x => exact sharp_identity_certificate M pv
  | coded pq hc t =>
    obtain ⟨i,hi,it⟩ := sharp_identity_certificate M (x := _) pv
    exact sharp_merge_certificate_rows M hc hi pq rp (.inl t) (.inl it)
  | flip h ih =>
    obtain ⟨c,hc,t⟩ := ih pv rp
    obtain ⟨i,hi,it⟩ := sharp_identity_certificate M (x := _) pv
    exact sharp_merge_certificate_rows M hc hi rp rp (.inr t) (.inl it)
  | chain h₁ h₂ ih₁ ih₂ =>
    obtain ⟨c,hc,ct⟩ := ih₁ pv rp
    obtain ⟨d,hd,dt⟩ := ih₂ pv rp
    exact sharp_merge_certificate_rows M hc hd rp rp (.inl ct) (.inl dt)

end IU13B2.Dyadic.InternalTree.Loom

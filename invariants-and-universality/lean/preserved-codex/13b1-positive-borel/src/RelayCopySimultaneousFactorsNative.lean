import RelayCopySimultaneousTableNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.CopyTable
variable {M : ZFCModel.{0}}

private theorem project_exists {n Y V F i : M.obj} (b : codes M n Y V) :
    ∃ G, project M n Y F i G := by
  obtain ⟨G,g⟩ := M.cut V (push F (push n (push i (M.env Y))))
    (fun q => ∃ t, M.mem t (q 1) ∧ M.Map t (q 2) (q 4) ∧
      ∀ h, M.mem h (q 2) → h ≠ q 3 → ∃ x, M.atPair (q 0) h x ∧ M.atPair t h x)
    (by sets16410)
  refine ⟨G,fun s => (g s).trans ?_⟩
  change (M.mem s V ∧ ∃ t, M.mem t F ∧ M.Map t n Y ∧
    ∀ h, M.mem h n → h ≠ i → ∃ x, M.atPair s h x ∧ M.atPair t h x) ↔ _
  constructor
  · rintro ⟨sv,t,tf,tm,agree⟩
    have sm := (b s).mp sv
    refine ⟨t,tf,sm,tm,?_⟩
    intro h hn ne
    obtain ⟨x,sx,tx⟩ := agree _ hn ne
    exact (map_at sm sx).trans (map_at tm tx).symm
  · rintro ⟨t,tf,sm,tm,agree⟩
    refine ⟨(b s).mpr sm,t,tf,tm,?_⟩
    intro h hn ne
    exact ⟨_,(sm.2 _ hn).2,(agree _ hn ne).symm ▸ (tm.2 _ hn).2⟩

/-- The same middle relation works with the left embedding read in either
direction. This includes the empty assignment and nonstandard arities. -/
theorem aligned_of_least {n X Y Z U V W D E : M.obj}
    (a : codes M n X U) (b : codes M n Y V) (c : codes M n Z W)
    (least : ∀ H, Closed M n X Z U W H → M.atPair H D E) :
    Aligned M n X Y Z U V W D E := by
  obtain ⟨R,r⟩ := aligned_relation a b c
  have put {D E : M.obj} (du : M.sub D U) (ew : M.sub E W)
      (p : Aligned M n X Y Z U V W D E) : M.atPair R D E :=
    (r.2 _ _ ((M.laws.power_spec _ _).mpr du) ((M.laws.power_spec _ _).mpr ew)).mpr p
  have get {D E : M.obj} (h : M.atPair R D E) :
      M.sub D U ∧ M.sub E W ∧ Aligned M n X Y Z U V W D E := by
    obtain ⟨d,e,du,ew,eq⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(M.laws.power_spec _ _).mp du,(M.laws.power_spec _ _).mp ew,(r.2 _ _ du ew).mp h⟩
  have closed : Closed M n X Z U W R := by
    constructor
    · intro i j ni nj d e test
      rcases test with ⟨l,r'⟩|⟨l,r'⟩
      · obtain ⟨F,f⟩ := Emb.atom_set b ni nj True
        exact put (fun _ h => ((l _).mp h).1) (fun _ h => ((r' _).mp h).1)
          ⟨F,fun _ h => ((f _).mp h).1,
            fun _ t => t.atoms _ _ ni nj _ _ (.inl ⟨l,f⟩),
            fun _ t => t.atoms _ _ ni nj _ _ (.inl ⟨f,l⟩),
            fun _ t => t.atoms _ _ ni nj _ _ (.inl ⟨f,r'⟩)⟩
      · obtain ⟨F,f⟩ := Emb.atom_set b ni nj False
        exact put (fun _ h => ((l _).mp h).1) (fun _ h => ((r' _).mp h).1)
          ⟨F,fun _ h => ((f _).mp h).1,
            fun _ t => t.atoms _ _ ni nj _ _ (.inr ⟨l,f⟩),
            fun _ t => t.atoms _ _ ni nj _ _ (.inr ⟨f,l⟩),
            fun _ t => t.atoms _ _ ni nj _ _ (.inr ⟨f,r'⟩)⟩
    · intro d e de p q dp eq
      obtain ⟨_,_,f,_,df,fd,fe⟩ := get de
      obtain ⟨g,fg⟩ := Emb.difference M V f
      exact put (fun _ h => ((dp _).mp h).1) (fun _ h => ((eq _).mp h).1)
        ⟨g,fun _ h => ((fg _).mp h).1,
          fun H t => t.neg _ _ (df H t) _ _ dp fg,
          fun H t => t.neg _ _ (fd H t) _ _ fg dp,
          fun H t => t.neg _ _ (fe H t) _ _ fg eq⟩
    · intro d e p q de pq l r' ml mr
      obtain ⟨du,ew,f,fv,df,fd,fe⟩ := get de
      obtain ⟨_,_,g,_,pg,gp,gq⟩ := get pq
      obtain ⟨h,mh⟩ := Emb.intersection M f g
      exact put (fun _ x => du _ ((ml _).mp x).1) (fun _ x => ew _ ((mr _).mp x).1)
        ⟨h,fun _ x => fv _ ((mh _).mp x).1,
          fun H t => t.conj _ _ _ _ (df H t) (pg H t) _ _ ml mh,
          fun H t => t.conj _ _ _ _ (fd H t) (gp H t) _ _ mh ml,
          fun H t => t.conj _ _ _ _ (fe H t) (gq H t) _ _ mh mr⟩
    · intro i ni d e de p q dp eq
      obtain ⟨_,_,f,_,df,fd,fe⟩ := get de
      obtain ⟨g,fg⟩ := project_exists (F := f) (i := i) b
      refine put ?_ ?_ ⟨g,?_,
        fun H t => t.some _ ni _ _ (df H t) _ _ dp fg,
        fun H t => t.some _ ni _ _ (fd H t) _ _ fg dp,
        fun H t => t.some _ ni _ _ (fe H t) _ _ fg eq⟩
      · intro x xx
        obtain ⟨_,_,m,_⟩ := (dp _).mp xx
        exact (a _).mpr m
      · intro x xx
        obtain ⟨_,_,m,_⟩ := (eq _).mp xx
        exact (c _).mpr m
      · intro x xx
        obtain ⟨_,_,m,_⟩ := (fg _).mp xx
        exact (b _).mpr m
  exact (get (least R closed)).2.2

end IU13B2.Dyadic.InternalTree.Loom.CopyTable

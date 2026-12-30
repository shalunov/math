import RelayCopiedCanonicalAttemptExtendsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

/-- Coherence is only needed at adjacent points of the copied path. -/
def CopiedPathSquares (M : ZFCModel.{0}) (L J P C : M.obj) :=
  ∀ k, M.mem k M.omega → ∀ f x,
    StageArrow M J (M.app P k) (M.app P (M.succ k)) f →
    M.mem x (M.app L (M.app P k)) →
    M.app (M.app C (M.succ k)) (M.app f x) = M.app (M.app C k) x

private theorem zero_in_next {k : M.obj} (kw : M.mem k M.omega) :
    M.mem M.empty (M.succ k) := by
  apply (M.mem_succ _ _).mpr
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 kw with e|lt|gt
  · exact .inr e
  · exact .inl lt
  · exact (M.laws.empty_spec _ gt).elim

private theorem copied_path_last {O P k j i : M.obj}
    (pm : M.Map P M.omega M.omega)
    (legal : ∀ a b, M.mem b M.omega → M.mem a b → M.atPair O (M.app P a) (M.app P b))
    (kw : M.mem k M.omega) (jk : M.mem j (M.succ k)) (ji : M.atPair P j i) :
    TreeStep M O i (M.app P k) := by
  rw [← map_at pm ji]
  rcases (M.mem_succ _ _).mp jk with lt|rfl
  · exact .inr (legal _ _ kw lt)
  · exact .inl rfl

private def CopiedRootRead (M : ZFCModel.{0}) (P C J A z π k : M.obj) :=
  ∀ l c f x y u, M.atPair P k l → M.atPair C k c → StageArrow M J z l f →
    M.mem x A → M.atPair f x y → M.atPair c y u → M.atPair π x u

/-- Propagate the original root reading through the actual internal path. -/
private theorem copied_root_reads {L O J F P C Q V π : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (pm : M.Map P M.omega M.omega) (zero : M.app P M.empty = M.empty)
    (legal : ∀ a b, M.mem b M.omega → M.mem a b → M.atPair O (M.app P a) (M.app P b))
    (cm : M.Map C M.omega V)
    (ce : ∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k))
    (root : ∀ x, M.mem x (M.app L M.empty) → M.atPair π x (M.app (M.app C M.empty) x))
    (sq : CopiedPathSquares M L J P C) :
    ∀ k, M.mem k M.omega → ∀ f x, StageArrow M J M.empty (M.app P k) f →
      M.mem x (M.app L M.empty) → M.atPair π x (M.app (M.app C k) (M.app f x)) := by
  have zw := M.laws.infinity.1.1
  have base : M.atPair P M.empty M.empty := Eq.mp (congrArg (M.atPair P M.empty) zero) (pm.2 _ zw).2
  have last k (kw : M.mem k M.omega) :=
    copied_path_last pm legal kw (zero_in_next kw) base
  have all : ∀ k, M.mem k M.omega → CopiedRootRead M P C J (M.app L M.empty) M.empty π k := by
    refine M.induct (push P (push C (push J (push (M.app L M.empty) (push M.empty (M.env π))))))
      (fun t => CopiedRootRead M (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 0))
      (by unfold CopiedRootRead StageArrow; sets16410) ?_ ?_
    · change CopiedRootRead M P C J (M.app L M.empty) M.empty π M.empty
      intro l c f x y u pl cc ff xx xy yu
      rw [← map_at pm pl,zero] at ff
      rw [← map_at cm cc] at yu
      have fe := orig.admissible _ _ _ zw zw (.inl rfl) ff
      have co := orig.cocycle _ _ _ _ _ _ zw zw zw (.inl rfl) (.inl rfl) ff ff ff _ xx
      have fix := fe.2.1 _ _ xx (fe.1.2 _ xx).1 co
      have ce₀ := ce _ zw
      rw [zero] at ce₀
      rw [← map_at fe.1 xy,← fix] at yu
      exact (map_at ce₀.1 yu) ▸ root _ xx
    · intro k kw ih
      change CopiedRootRead M P C J (M.app L M.empty) M.empty π k at ih
      change CopiedRootRead M P C J (M.app L M.empty) M.empty π (M.succ k)
      intro l c f x y u pl cc ff xx xy yu
      rw [← map_at pm pl] at ff
      rw [← map_at cm cc] at yu
      have sw := M.laws.infinity.1.2 _ kw
      have old := (pm.2 _ kw).1
      have new := (pm.2 _ sw).1
      have step : TreeStep M O (M.app P k) (M.app P (M.succ k)) :=
        .inr (legal _ _ sw ((M.mem_succ _ _).mpr (.inr rfl)))
      obtain ⟨a,aa⟩ := orig.arrow _ _ zw old (last _ kw)
      obtain ⟨b,bb⟩ := orig.arrow _ _ old new step
      have ax := (orig.admissible _ _ _ zw old (last _ kw) aa).1.2 _ xx
      have fe := orig.admissible _ _ _ zw new (last _ sw) ff
      have co := orig.cocycle _ _ _ _ _ _ zw old new (last _ kw) step aa bb ff _ xx
      have read := map_at (ce _ sw).1 yu
      rw [← map_at fe.1 xy,co,sq _ kw _ _ bb ax.1] at read
      exact read ▸ ih _ _ _ _ _ _ (pm.2 _ kw).2 (cm.2 _ kw).2 aa xx ax.2
        ((ce _ kw).1.2 _ ax.1).2
  intro k kw f x ff xx
  have ax := (orig.admissible _ _ _ zw (pm.2 _ kw).1 (last _ kw) ff).1.2 _ xx
  exact all _ kw _ _ _ _ _ _ (pm.2 _ kw).2 (cm.2 _ kw).2 ff xx ax.2
    ((ce _ kw).1.2 _ ax.1).2

/-- The selection criterion refers only to graph entries of fixed parameters.
The tree itself supplies all node validity conditions. -/
def CopiedCanonicalStage (M : ZFCModel.{0}) (P C E J k X : M.obj) :=
  ∃ n p g l c, n = M.succ k ∧ AttemptShape M X n p g ∧ M.sub p P ∧
    M.atPair P k l ∧ M.atPair C k c ∧
    ∀ i σ, M.atPair g i σ → NodeCanonicalRow M n E J l c i σ

private theorem copied_canonical_stages_extend {L O J F P C Q V E π X Y k : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (pm : M.Map P M.omega M.omega)
    (legal : ∀ a b, M.mem b M.omega → M.mem a b → M.atPair O (M.app P a) (M.app P b))
    (cm : M.Map C M.omega V)
    (ce : ∀ a, M.mem a M.omega → Elementary M (M.app L (M.app P a)) Q (M.app C a))
    (sq : CopiedPathSquares M L J P C)
    (kw : M.mem k M.omega)
    (xn : ActualAttemptNode M M.omega M.empty O E J π Q X)
    (yn : ActualAttemptNode M M.omega M.empty O E J π Q Y)
    (xs : CopiedCanonicalStage M P C E J k X)
    (ys : CopiedCanonicalStage M P C E J (M.succ k) Y) :
    ActualAttemptExtends M Y X := by
  obtain ⟨n,p,g,l,c,rfl,xsh,ps,pl,cc,xr⟩ := xs
  obtain ⟨n',p',g',l',c',rfl,ysh,ps',pl',cc',yr⟩ := ys
  rw [← map_at pm pl,← map_at cm cc] at xr
  rw [← map_at pm pl',← map_at cm cc'] at yr
  have xmap := (actual_attempt_shape_maps xn xsh).2.2.1
  have ymap := (actual_attempt_shape_maps yn ysh).2.2.1
  have rows := actual_attempt_shape_rows xn xsh
  have sw := M.laws.infinity.1.2 _ kw
  have sub : M.sub p p' := by
    intro z zp
    obtain ⟨a,an,rfl⟩ := xmap.1 _ zp
    have larger := ymap.2 _ ((M.mem_succ _ _).mpr (.inl an))
    have eq := (map_at pm (ps' _ larger.2)).symm.trans (map_at pm (ps _ zp))
    exact eq ▸ larger.2
  obtain ⟨a,rfl,rfl⟩ := xsh
  obtain ⟨b,rfl,rfl⟩ := ysh
  refine actual_copied_canonical_nodes_extend ((M.mem_succ _ _).mpr (.inr rfl)) sub ?_
    (ord_mem M.omega_ord (M.laws.infinity.1.2 _ sw))
  intro i σ τ iσ iτ
  obtain ⟨j,ji⟩ := (rows.1 i).mpr ⟨σ,iσ⟩
  obtain ⟨jn,iw⟩ := pair_domain xmap ji
  have il := copied_path_last pm legal kw jn (ps _ ji)
  have il' := copied_path_last pm legal sw ((M.mem_succ _ _).mpr (.inl jn)) (ps _ ji)
  have ll' : TreeStep M O (M.app P k) (M.app P (M.succ k)) :=
    .inr (legal _ _ sw ((M.mem_succ _ _).mpr (.inr rfl)))
  obtain ⟨e,f,ie,ff,rs⟩ := xr _ _ iσ
  obtain ⟨e',f',ie',ff',rt⟩ := yr _ _ iτ
  obtain rfl := ef _ _ _ ie ie'
  obtain ⟨d,id',dm⟩ := em _ iw
  rw [← ef _ _ _ ie id'] at dm
  have lw := (pm.2 _ kw).1
  have lw' := (pm.2 _ sw).1
  have fe := orig.admissible _ _ _ iw lw il ff
  have fe' := orig.admissible _ _ _ iw lw' il' ff'
  obtain ⟨h,hh⟩ := orig.arrow _ _ lw lw' ll'
  refine ⟨e,f,f',_,_,_,_,_,_,_,dm,fe.1,fe'.1,(ce _ kw).1,(ce _ sw).1,?_,rs,rt,?_⟩
  · intro x xx
    have co := orig.cocycle _ _ _ _ _ _ iw lw lw' il ll' ff hh ff' _ xx
    rw [co,sq _ kw _ _ hh (fe.1.2 _ xx).1]
  · intro z zz
    obtain ⟨_,_,_,_,atom⟩ := rows.2.2.1 _ _ iσ
    obtain ⟨x,y,_,_,eq⟩ := atom.1.1 _ zz
    exact ⟨x,y,eq⟩

/-- Construct a branch in the original model's complete attempt tree from
the copied path, an elementary roster and its adjacent commuting squares.
The selected stage at k has length succ k, even for nonstandard k. -/
theorem actual_canonical_attempt_branch {L O J F P C Q V E π A R μ : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (r : ∀ X, M.mem X R ↔ ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.atPair μ X Y ↔ M.mem X R ∧ M.mem Y R ∧ ActualAttemptExtends M X Y)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (pm : M.Map P M.omega M.omega) (zero : M.app P M.empty = M.empty)
    (legal : ∀ a b, M.mem b M.omega → M.mem a b → M.atPair O (M.app P a) (M.app P b))
    (cm : M.Map C M.omega V)
    (ce : ∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k))
    (root : ∀ x, M.mem x (M.app L M.empty) → M.atPair π x (M.app (M.app C M.empty) x))
    (sq : CopiedPathSquares M L J P C) :
    ∃ S, M.Map S M.omega R ∧
      ∀ k, M.mem k M.omega → M.atPair μ (M.app S (M.succ k)) (M.app S k) := by
  have roots := copied_root_reads orig pm zero legal cm ce root sq
  obtain ⟨D,dr⟩ := M.relate M.omega R (push P (push C (push E (M.env J))))
    (fun q => CopiedCanonicalStage M (q 2) (q 3) (q 4) (q 5) (q 0) (q 1))
    (by unfold CopiedCanonicalStage AttemptShape NodeCanonicalRow StageArrow AttemptCanonicalRead
        sets16410)
  change M.Rel M.omega R D (CopiedCanonicalStage M P C E J) at dr
  obtain ⟨S,sm,sr⟩ := select dr (by
    intro k kw
    have sw := M.laws.infinity.1.2 _ kw
    have zw := zero_in_next kw
    obtain ⟨p,pr⟩ := M.relate (M.succ k) M.omega (M.env P)
      (fun q => M.atPair (q 2) (q 0) (q 1)) (by sets16410)
    change M.Rel (M.succ k) M.omega p (M.atPair P) at pr
    obtain ⟨mp,read⟩ := pr.map (by
      intro j jn
      have jm := pm.2 _ (M.omega_ord.1 _ sw _ jn)
      exact ⟨_,jm.1,jm.2,fun _ _ h => (map_at pm h).symm⟩)
    have ps : M.sub p P := by
      intro z zz
      obtain ⟨j,jn,rfl⟩ := mp.1 _ zz
      exact read _ jn
    have base : M.atPair p M.empty M.empty :=
      (pr.2 _ _ zw M.laws.infinity.1.1).mpr (Eq.mp (congrArg (M.atPair P M.empty) zero) (pm.2 _ M.laws.infinity.1.1).2)
    have path : ∀ a b i j, M.mem a b → M.atPair p a i → M.atPair p b j → M.atPair O i j := by
      intro a b i j ab ai bj
      rw [← map_at pm (ps _ ai),← map_at pm (ps _ bj)]
      exact legal _ _ (pair_domain pm (ps _ bj)).1 ab
    have last : ∀ j i, M.atPair p j i → TreeStep M O i (M.app P k) :=
      fun _ _ h => copied_path_last pm legal kw (pair_domain mp h).1 (ps _ h)
    obtain ⟨g,node,rows⟩ := actual_attempt_canonical_node orig sw zw (pm.2 _ kw).1 mp base
      path last em ef ac (ce _ kw) (roots _ kw)
    exact ⟨_,(r _).mpr node,_,p,g,_,_,rfl,⟨_,rfl,rfl⟩,ps,(pm.2 _ kw).2,(cm.2 _ kw).2,rows⟩)
  refine ⟨S,sm,?_⟩
  intro k kw
  have sw := M.laws.infinity.1.2 _ kw
  have xx := (sm.2 _ kw).1
  have yy := (sm.2 _ sw).1
  exact (m _ _).mpr ⟨yy,xx,copied_canonical_stages_extend orig em ef pm legal cm ce sq kw
    ((r _).mp xx) ((r _).mp yy) (sr _ kw) (sr _ sw)⟩

end IU13B2.Dyadic.InternalTree.Loom

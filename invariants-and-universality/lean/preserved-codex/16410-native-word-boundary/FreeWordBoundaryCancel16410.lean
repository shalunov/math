import FreeWordProductRead16410

/-! One actual cancellation of opposite letters across the boundary
of a product of two reduced words. The shortened words are original
prefix/suffix restrictions, not new unspecified representatives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7800000
set_option maxRecDepth 6800

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem one_nat (M : ZFCModel.{0}) : M.mem M.one M.omega :=
  M.laws.infinity.1.2 _ M.laws.infinity.1.1

private theorem zero_one (M : ZFCModel.{0}) : M.mem M.empty M.one :=
  (M.mem_succ _ _).mpr (.inr rfl)

/-- A shifted terminal interval of an originally reduced word is
reduced, with the same signed-letter adjacency. -/
theorem reduced_join_suffix {S opp n k f l r input : M.obj}
    (hk : M.mem k M.omega) (off : NatOffset M n f) (R : M.Map r k S)
    (J : JoinedMap M S n k f l r input) (red : Reduced M opp input) :
    Reduced M opp r := by
  intro i j a b adj pa pb
  have il := (pair_domain R pa).1
  have jl := (pair_domain R pb).1
  have iω := M.omega_ord.1 _ hk _ il
  have jω := M.omega_ord.1 _ hk _ jl
  have next : M.app f j = M.succ (M.app f i) :=
    (congrArg (M.app f) adj).trans (off.step i iω)
  have eA := (J.right i il).trans (map_at R pa)
  have eB := (J.right j jl).trans (map_at R pb)
  exact red _ _ _ _ next
    (eA ▸ (J.map.2 _ ((nat_offset_order off iω hk).mp il)).2)
    (eB ▸ (J.map.2 _ ((nat_offset_order off jω hk).mp jl)).2)

/-- A single letter appended to a prefix of a reduced word reads
back as the literal whole word in the group product. -/
theorem one_letter_reduced_product {S opp D n leftPart l f a : M.obj} {G : GroupCode M}
    (char : ∀ z, M.mem z G.carrier ↔ Code M S M.omega opp z)
    (T : ProductTable M S G.carrier opp D G.mul) (hn : M.mem n M.omega)
    (P : M.Map leftPart n S) (L : M.Map l (M.succ n) S) (F : M.Map f M.one S)
    (pre : Prefix M leftPart l) (last : M.atPair l n a) (fa : M.atPair f M.empty a)
    (red : Reduced M opp l) :
    G.prod (M.ordered n leftPart) (M.ordered M.one f) = M.ordered (M.succ n) l := by
  have w : Code M S M.omega opp (M.ordered n leftPart) :=
    code_read.mpr ⟨hn,P,reduced_prefix pre red⟩
  have single : Code M S M.omega opp (M.ordered M.one f) :=
    code_read.mpr ⟨one_nat M,F,singleton_reduced F⟩
  have target : Code M S M.omega opp (M.ordered (M.succ n) l) :=
    code_read.mpr ⟨M.laws.infinity.1.2 _ hn,L,red⟩
  have step := product_single_step char T ((char _).mpr w) F fa
  have cancel : ¬CanCancel M opp n leftPart a := by
    rintro ⟨i,b,e,p,ba⟩
    exact red i n b a e (pre _ _ p) last ba
  exact step_unique w ((char _).mp (table_value_mem T ((char _).mpr w) ((char _).mpr single)))
    target step (step_read.mpr (.inr ⟨rfl,pre,last,cancel⟩))

/-- Shorten both input words by the adjacent cancelling boundary pair.
The original right word is recovered as the actual joined first
letter and its untouched shifted suffix. The group product is
unchanged, even if more cancellations are still possible. -/
theorem cancel_original_boundary {A S opp D n k l r : M.obj} {G : GroupCode M}
    (I : Signed M A S opp)
    (char : ∀ z, M.mem z G.carrier ↔ Code M S M.omega opp z)
    (T : ProductTable M S G.carrier opp D G.mul) (eG : G.id = M.ordered M.empty M.empty)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (nonempty : M.mem M.empty k)
    (L : M.Map l (M.succ n) S) (R : M.Map r k S)
    (left : Reduced M opp l) (right : Reduced M opp r)
    (opposite : M.app r M.empty = M.app opp (M.app l n)) :
    ∃ leftPart j f first suffix,
      M.Map leftPart n S ∧ Prefix M leftPart l ∧ Reduced M opp leftPart ∧
      M.mem j M.omega ∧ NatOffset M M.one f ∧ M.app f j = k ∧
      M.Map first M.one S ∧ M.Map suffix j S ∧ JoinedMap M S M.one j f first suffix r ∧
      Reduced M opp suffix ∧
      G.prod (M.ordered (M.succ n) l) (M.ordered k r) =
        G.prod (M.ordered n leftPart) (M.ordered j suffix) := by
  have lead : M.one = k ∨ M.mem M.one k := by
    rcases M.omega_ord.2.2 _ _ (one_nat M) hk with e|e|e
    · exact .inl e
    · exact .inr e
    · rcases (M.mem_succ M.empty k).mp e with bad|same
      · exact (M.laws.empty_spec _ bad).elim
      · exact (not_self M _ (same ▸ nonempty)).elim
  obtain ⟨b,P,pre⟩ := restrict_prefix L
    (show M.sub n (M.succ n) from fun i hi => (M.mem_succ _ _).mpr (.inl hi))
  obtain ⟨j,f,first,suffix,jN,off,fj,F,V,J⟩ := split_existing_map (one_nat M) hk lead R
  have redP := reduced_prefix pre left
  have redV := reduced_join_suffix jN off V J right
  let a := M.app l n
  have aS : M.mem a S := (L.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  obtain ⟨d,C,da,codeD⟩ := singleton_word (opp := opp) aS
  have db : M.atPair first M.empty (M.app opp a) :=
    ((J.left _ (zero_one M)).symm.trans opposite) ▸ (F.2 _ (zero_one M)).2
  let x := M.ordered n b
  let aWord := M.ordered M.one d
  let bWord := M.ordered M.one first
  let y := M.ordered j suffix
  have hx : M.mem x G.carrier := (char _).mpr (code_read.mpr ⟨hn,P,redP⟩)
  have ha : M.mem aWord G.carrier := (char _).mpr codeD
  have hb : M.mem bWord G.carrier := (char _).mpr (code_read.mpr ⟨one_nat M,F,singleton_reduced F⟩)
  have hy : M.mem y G.carrier := (char _).mpr (code_read.mpr ⟨jN,V,redV⟩)
  have Lprod : G.prod x aWord = M.ordered (M.succ n) l :=
    one_letter_reduced_product char T hn P L C pre (L.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2 da left
  have Rprod : G.prod bWord y = M.ordered k r :=
    (product_read_reduced_join char T (one_nat M) jN off F V (singleton_reduced F) redV J right).trans
      (congrArg (fun u => M.ordered u r) fj)
  have unit : G.prod aWord bWord = G.id :=
    (singleton_inverse_pair I char T aS C F da db).1.trans eG.symm
  refine ⟨b,j,f,first,suffix,P,pre,redP,jN,off,fj,F,V,J,redV,?_⟩
  calc
    G.prod (M.ordered (M.succ n) l) (M.ordered k r) = G.prod (G.prod x aWord) (G.prod bWord y) := by
      rw [Lprod,Rprod]
    _ = G.prod x (G.prod aWord (G.prod bWord y)) := G.assoc _ _ _ hx ha (table_value_mem T hb hy)
    _ = G.prod x (G.prod (G.prod aWord bWord) y) := congrArg (G.prod x) (G.assoc _ _ _ ha hb hy).symm
    _ = G.prod x (G.prod G.id y) := congrArg (fun z => G.prod x (G.prod z y)) unit
    _ = G.prod x y := congrArg (G.prod x) (G.unit_law _ hy).1

end IU16410.FreeWord

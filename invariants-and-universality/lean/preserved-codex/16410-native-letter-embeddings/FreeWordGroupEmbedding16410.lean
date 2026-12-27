import FreeWordGroup16410

/-! The actual inclusion of the two model-coded signed-word groups
associated to nested alphabets. No abstract free-product hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option maxRecDepth 6500

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem signed_finite_subrun {A B S V p q W T l n w u : M.obj}
    (I : Signed M A S p) (J : Signed M B V q) (sub : M.sub A B)
    (left : ∀ z, M.mem z W ↔ Code M S M.omega p z)
    (right : ∀ z, M.mem z T ↔ Code M V M.omega q z)
    (P : FiniteRun M W p l n w u) :
    FiniteRun M T q l n w u := by
  have inc : M.sub W T :=
    fun z hz => (right _).mpr (signed_subword I J sub ((left _).mp hz))
  refine ⟨⟨P.map.1,fun i hi => ⟨inc _ (P.map.2 i hi).1,(P.map.2 i hi).2⟩⟩,P.start_eq,?_⟩
  intro i hi
  exact signed_substep I J sub
    ((left _).mp (P.map.2 _ ((M.mem_succ _ _).mpr (.inl hi))).1) (P.step _ hi)

theorem signed_group_product_agrees {A B S V p q D E x y : M.obj} {G H : GroupCode M}
    (I : Signed M A S p) (J : Signed M B V q) (sub : M.sub A B)
    (left : ∀ z, M.mem z G.carrier ↔ Code M S M.omega p z)
    (right : ∀ z, M.mem z H.carrier ↔ Code M V M.omega q z)
    (P : ProductTable M S G.carrier p D G.mul) (Q : ProductTable M V H.carrier q E H.mul)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.prod x y = H.prod x y := by
  obtain ⟨n,l,eq,hn,L,_⟩ := (left _).mp hy
  have inc : M.sub G.carrier H.carrier :=
    fun z hz => (right _).mpr (signed_subword I J sub ((left _).mp hz))
  have L' : M.Map l n V :=
    ⟨L.1,fun i hi => ⟨I.subletters J sub _ (L.2 i hi).1,(L.2 i hi).2⟩⟩
  obtain ⟨u,U,_⟩ := finite_run_from_stack left ((left _).mp hx) L hn
  have same := signed_finite_subrun I J sub left right U
  exact (P.eval x y n l u hx hy eq hn L U).trans
    (Q.eval x y n l u (inc _ hx) (inc _ hy) eq hn L' same).symm

/-- A genuine GroupCode embedding on the very same word objects.
The operation comparison is the identical finite normalization run,
not a transported group structure or an assumed homomorphism. -/
theorem signed_subalphabet_embedding {A B S V p q D E : M.obj} {G H : GroupCode M}
    (I : Signed M A S p) (J : Signed M B V q) (sub : M.sub A B)
    (left : ∀ z, M.mem z G.carrier ↔ Code M S M.omega p z)
    (right : ∀ z, M.mem z H.carrier ↔ Code M V M.omega q z)
    (P : ProductTable M S G.carrier p D G.mul) (Q : ProductTable M V H.carrier q E H.mul)
    (idG : G.id = M.ordered M.empty M.empty) (idH : H.id = M.ordered M.empty M.empty) :
    ∃ f, Embedding G H f ∧ (∀ x, M.mem x G.carrier → M.app f x = x) := by
  obtain ⟨f,F,inj,eq,_⟩ := signed_word_inclusion I J sub left right
  refine ⟨f,⟨⟨F,(eq _ G.unit_mem).trans (idG.trans idH.symm),?_⟩,inj⟩,eq⟩
  intro x y hx hy
  have xy : M.mem (G.prod x y) G.carrier := table_value_mem P hx hy
  rw [eq _ xy,eq _ hx,eq _ hy]
  exact signed_group_product_agrees I J sub left right P Q hx hy

theorem exists_signed_subalphabet_groups {A B : M.obj} (sub : M.sub A B) :
    ∃ (S V p q : M.obj) (G H : GroupCode M) (D E f : M.obj),
      Signed M A S p ∧ Signed M B V q ∧
      (∀ z, M.mem z G.carrier ↔ Code M S M.omega p z) ∧
      (∀ z, M.mem z H.carrier ↔ Code M V M.omega q z) ∧
      ProductTable M S G.carrier p D G.mul ∧ ProductTable M V H.carrier q E H.mul ∧
      G.id = M.ordered M.empty M.empty ∧ H.id = M.ordered M.empty M.empty ∧
      Embedding G H f ∧ (∀ x, M.mem x G.carrier → M.app f x = x) := by
  obtain ⟨S,p,G,D,I,left,P,idG⟩ := signed_group_table A
  obtain ⟨V,q,H,E,J,right,Q,idH⟩ := signed_group_table B
  obtain ⟨f,emb,same⟩ := signed_subalphabet_embedding I J sub left right P Q idG idH
  exact ⟨S,V,p,q,G,H,D,E,f,I,J,left,right,P,Q,idG,idH,emb,same⟩

end IU16410.FreeWord

import IU883PrefixCompose
open IU16410 IU823FO IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883.Causal
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b : Γ → Real M}
variable {x y u v z : Real M} {n m L : N M}

/-- Literal symbol, causality, symmetry, tail and decoder laws. -/
def Laws (M : Model.{u}) :=
  (∀ x y : Real M, ∀ n : N M, History x y n ∧
    (memory x y n = 0 ∨ memory x y n = 1 ∨ memory x y n = S 1) ∧
    (bit x n = bit y n →
      bit (encode x y) (ev n) = 0 ∧ bit (encode x y) (S (ev n)) = bit x n) ∧
    (bit x n ≠ bit y n → Clear x y n →
      bit (encode x y) (ev n) = 1 ∧ bit (encode x y) (S (ev n)) = 0) ∧
    (∀ m, bit x n ≠ bit y n → LastAt x y n m →
      bit (encode x y) (ev n) = 1 ∧ bit (encode x y) (S (ev n)) = bx (bit x n) (bit x m))) ∧
  (∀ x y u v : Real M, ∀ L, Close x u L → Close y v L →
    Close (encode x y) (encode u v) (plus L L)) ∧
  (∀ x y : Real M, encode x y = encode y x) ∧
  (∀ x y u v : Real M, encode x y = encode u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
  (∀ x y u v : Real M, E0 (encode x y) (encode u v) ↔ SamePair x y u v) ∧
  (∀ x y : Real M, Rows (encode x y) x y ∧
    Normal (rowZero (encode x y)) (rowOne (encode x y)) ∧
    encode (rowZero (encode x y)) (rowOne (encode x y)) = encode x y) ∧
  (∀ x y : Real M, ∀ L, Close x y (plus L L) →
    Close (rowZero x) (rowZero y) L ∧ Close (rowOne x) (rowOne y) L) ∧
  (∀ x y : Real M, ∀ i, (∀ j, j < i → bit (encode x y) (ev j) = 0) →
    bit (encode x y) (ev i) = 1 →
    bit (rowZero (encode x y)) i = 0 ∧ bit (rowOne (encode x y)) i = 1)

theorem laws (M : Model.{u}) : Laws M :=
  ⟨fun x y n => ⟨history_spec x y n,three_states x y n,common_symbol,first_symbol,
      fun _ => later_symbol⟩,
    fun _ _ _ _ _ => causal,transpose,fiber_exact,reduction,on_image,
    fun _ _ _ => decoder_prefix,first_orientation⟩

def Tables (M : Model.{u}) (T F D E I : M.obj) (c d e : Real M) :=
  Exact M T ∧ GraphCode M T c ∧ Realization M Stream F c ∧
  Realization M rowZero D d ∧ Realization M rowOne E e ∧
  (∀ x y : Real M, value T x y = (encode x y).v ∧ read M F (join x y).v = value T x y) ∧
  (∀ q, M.mem q I ↔ ∃ x y : Real M, q = (encode x y).v) ∧
  (∀ z : Real M, M.mem z.v I ↔ encode (rowZero z) (rowOne z) = z)

theorem tables (M : Model.{u}) : ∃ T F D E I c d e, Tables M T F D E I c d e := by
  obtain ⟨T,t⟩ := table M
  obtain ⟨F,c,f⟩ := stream_coded M
  obtain ⟨D,E,d,e,p,q⟩ := decoder_coded M
  obtain ⟨I,r,k⟩ := coded_image M
  refine ⟨T,F,D,E,I,c,d,e,t,graph_code t f,f,p,q,fun x y => ⟨table_read t x y,?_⟩,r,k⟩
  rw [f.2,stream_spec,table_read t]

def ReadPair (M : Model.{u}) (P Q : M.obj) (w x y : Real M) :=
  (read M P w.v = x.v ∧ read M Q w.v = y.v) ∨
  (read M P w.v = y.v ∧ read M Q w.v = x.v)

/-- H is the joined-pair input graph followed by G. P and Q apply the
actual continuous inverse L before the two decoder graphs D and E. -/
def Dock (M : Model.{u}) (T F D E G L R : M.obj) :=
  ∃ H P Q h p q, Composite M F G H h ∧ Composite M L D P p ∧ Composite M L E Q q ∧
    (∀ x y : Real M, let w := testPoint G T x y
      read M H (join x y).v = w.v ∧ M.mem w.v R ∧
      read M L w.v = (encode x y).v ∧ ReadPair M P Q w x y) ∧
    (∀ x y u v : Real M,
      degree (testPoint G T x y) = degree (testPoint G T u v) ↔ SamePair x y u v)

def Misses (M : Model.{u}) (T G R : M.obj) :=
  ∀ S : M.obj, (∀ w z : Real M, degree w = degree z → read M S w.v = read M S z.v) →
    ∃ x y : Real M, degree x ≠ degree y ∧ M.mem (testPoint G T x y).v R ∧
      read M S (testPoint G T x y).v ≠ degree x ∧ read M S (testPoint G T x y).v ≠ degree y

theorem point {T : M.obj} (t : Exact M T) (G : M.obj) (x y : Real M) :
    testPoint G T x y = actOn G (encode x y) := by
  rw [testPoint,table_read t,view_eq]

theorem dock {T F D E I G L R : M.obj} {c d e r s : Real M}
    (t : Tables M T F D E I c d e) (g : Carrier M G L R r s) :
    Dock M T F D E G L R := by
  obtain ⟨a,_,f,b,k,_,_,_⟩ := t
  obtain ⟨gm,lm,_,red,inv,im,_⟩ := g
  obtain ⟨H,h,gh⟩ := compose_coded f.1 gm
  obtain ⟨P,p,dp⟩ := compose_coded lm b.1
  obtain ⟨Q,q,eq⟩ := compose_coded lm k.1
  refine ⟨H,P,Q,h,p,q,gh,dp,eq,?_,?_⟩
  · intro x y
    let w := testPoint G T x y
    have j : w.v = read M G (encode x y).v := by unfold w; rw [point a,raw_act gm.1]
    have m : read M L w.v = (encode x y).v := by rw [j,inv]
    refine ⟨?_,(im _).mpr ⟨encode x y,j⟩,m,?_⟩
    · rw [gh.2,f.2,stream_spec]
      exact j.symm
    · change ReadPair M P Q w x y
      unfold ReadPair
      rw [dp.2,eq.2,m,b.2,k.2]
      rcases (on_image x y).1 with ⟨r₀,r₁⟩|⟨r₀,r₁⟩
      · exact .inl ⟨congrArg Real.v r₀,congrArg Real.v r₁⟩
      · exact .inr ⟨congrArg Real.v r₀,congrArg Real.v r₁⟩
  · intro x y u v
    rw [point a,point a]
    exact (red _ _).symm.trans (reduction _ _ _ _)

theorem apply_obstruction {T G R : M.obj} (t : Exact M T) (o : AtCarrier M G R) :
    Misses M T G R := by
  intro S
  apply o T S
  intro x y u v _ p q
  rw [table_read t,table_read t,view_eq,view_eq]
  exact (reduction _ _ _ _).mpr (.inr ⟨q.symm,p.symm⟩)

/-- Component only. The compact carrier, its inverse and the arbitrary
selector theorem are supplied together by the frozen result, exactly once. -/
theorem prefix_transducer_and_docking (M : Model.{u}) (ad : AD M) :
    Laws M ∧ ∃ T F D E I c d e, Tables M T F D E I c d e ∧
      ∃ G L R g l, Carrier M G L R g l ∧ AllEvents M ∧ PairObstruction M ∧ AtCarrier M G R ∧
        Dock M T F D E G L R ∧ Misses M T G R := by
  obtain ⟨T,F,D,E,I,c,d,e,t⟩ := tables M
  obtain ⟨G,L,R,g,l,k,b,p,o⟩ := internal_obstruction_and_carrier_8_8_3 M ad
  exact ⟨laws M,T,F,D,E,I,c,d,e,t,G,L,R,g,l,k,b,p,o,dock t k,apply_obstruction t.1 o⟩

end IU883.Causal

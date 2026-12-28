import IU1712QueriesRead
/-! Ground operation tables for any name A for a set of queries. There
is no fixed bound on the ranks of vertices or of competing host rosters.
The same tables can be read with every generic filter on this order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Collect
variable {M R Y L t x : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
  {φ : Sentence} {v : Nat → ZFSet.{u}} {A : Code P} {k : Kind}

theorem Registry.retrieve (B : GroundZF M) (reg : Registry A v φ R Y)
    (hv : Names P v) (gen : Generic P G) (xa : x ∈ A.get G)
    {d : ZFSet.{u} → Prop}
    (spec : ∀ y ∈ extension P G,
      Holds (extension P G) (push y (push x (readArgs P G v))) φ ↔ d y)
    (ex : ∃ y ∈ extension P G, d y) (q : P.Conditions) (qg : q ∈ G) :
    ∃ y ∈ extension P G, ReadEntry G R Y x y q ∧ d y := by
  obtain ⟨y,ym,h⟩ := ex
  obtain ⟨a,m,l,b⟩ := reg.read B hv gen xa ⟨_,ym,(spec y ym).mpr h⟩ q qg
  exact ⟨_,m,l,(spec _ m).mp b⟩

/-- R and U select a winning roster. S and V select responses for
queries paired with that roster. T and W select counterexamples. -/
structure Tables (B : GroundZF M) (lm : L ∈ M) (tm : t ∈ M)
    (om : ({∅} : ZFSet.{u}) ∈ M) (k : Kind) (A C : Code P)
    (R U S V T W : ZFSet.{u}) : Prop where
  winners : Registry (Code.old B P om) (Code.args (Code.old B P lm) (Code.old B P tm))
    (winCode (ground_space P B) k) R U
  pool : ∀ G : Set P.Conditions, Generic P G →
    ∀ x y q, ReadEntry G R U x y q → y ∈ C.get G
  responses : Registry (Code.cross B C A) (Code.args (Code.old B P lm) (Code.old B P tm))
    (responseCode (ground_space P B) k) S V
  obstructions : Registry A (Code.args (Code.old B P lm) (Code.old B P tm))
    (missCode (ground_space P B) k) T W

theorem prepare_tables (B : GroundZF M) (z : CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (lm : L ∈ M) (tm : t ∈ M) (om : ({∅} : ZFSet.{u}) ∈ M) (k : Kind) (A : Code P) :
    ∃ C R U S V T W, Tables B lm tm om k A C R U S V T W := by
  have h := Code.args_names (Code.old B P lm) (Code.old B P tm)
  obtain ⟨R,U,r⟩ := registry B z ac (Code.old B P om) (winCode (ground_space P B) k) h
  obtain ⟨C,c⟩ := r.enclose B
  obtain ⟨S,V,s⟩ := registry B z ac (Code.cross B C A) (responseCode (ground_space P B) k) h
  obtain ⟨T,W,t⟩ := registry B z ac A (missCode (ground_space P B) k) h
  exact ⟨_,_,_,_,_,_,_,r,c,s,t⟩

def Serves (A : Code P) (G : Set P.Conditions) (k : Kind) (L t R U S V T W : ZFSet.{u}) :=
  let N := extension P G
  (∀ q ∈ G, ∃ w ∈ N, ReadEntry G R U ∅ w q ∧ Win N k L t w ∧
    ∀ X ∈ N, ∀ D ∈ N, pair X D ∈ A.get G → Guest N k L X D →
      ∀ p ∈ G, ∃ y ∈ N, ReadEntry G S V (pair w (pair X D)) y p ∧
        Response N k (pair w (pair X D)) y) ∧
  (∀ I ∈ N, ∀ F ∈ N, pair I F ∈ A.get G → Hosts N k L I F → ¬ Below N t I →
    ∀ p ∈ G, ∃ x ∈ N, ReadEntry G T W (pair I F) x p ∧ Miss N k L (pair I F) x)

variable {B : GroundZF M} {lm : L ∈ M} {tm : t ∈ M} {om : ({∅} : ZFSet.{u}) ∈ M}
  {C : Code P} {U S V T W : ZFSet.{u}}

theorem Tables.serve (a : Tables B lm tm om k A C R U S V T W) (g : Generic P G)
    (m : Minimum (extension P G) k L t) : Serves A G k L t R U S V T W := by
  have Z := ground_space P B
  have Z' := generic_space B g
  have hv := Code.args_names (Code.old B P lm) (Code.old B P tm)
  let v := Code.args (Code.old B P lm) (Code.old B P tm)
  have h : Params (extension P G) (readArgs P G v) := fun i =>
    (mem_extension P G _).mpr ⟨_,(hv i).1,(hv i).2,rfl⟩
  have e₀ : readArgs P G v 0 = L := Code.old_get B lm g
  have e₁ : readArgs P G v 1 = t := Code.old_get B tm g
  constructor
  · intro q qg
    have e : (∅ : ZFSet.{u}) ∈ (Code.old B P om).get G := by
      rw [Code.old_get B om g]
      exact mem_singleton.mpr rfl
    have em := Z'.down ((Code.old B P om).mem G) e
    have win (w) (wm : w ∈ extension P G) :
        Holds (extension P G) (push w (push ∅ (readArgs P G v))) (winCode Z k) ↔
          Win (extension P G) k L t w := by
      refine (win_spec Z Z' k ((h.cons em).cons wm)).trans ?_
      change Win _ _ (readArgs P G v 0) (readArgs P G v 1) w ↔ _
      rw [e₀,e₁]
    obtain ⟨w,wm,r,f⟩ := a.winners.retrieve B hv g e win (produce_win Z' m) q qg
    refine ⟨_,wm,r,f,?_⟩
    intro X xm D dm l guest p pg
    have cp : pair w (pair X D) ∈ (Code.cross B C A).get G := by
      rw [Code.cross_get B C A g]
      exact pair_mem_prod.mpr ⟨a.pool _ g _ _ _ r,l⟩
    have cm := Z'.pairing wm (Z'.pairing xm dm)
    exact a.responses.retrieve B hv g cp
      (fun _ ym => response_spec Z Z' k ((h.cons cm).cons ym)) (produce_map Z' f xm dm guest) p pg
  intro I im F fm l fam small p pg
  have cm := Z'.pairing im fm
  have miss (x) (xm : x ∈ extension P G) :
      Holds (extension P G) (push x (push (pair I F) (readArgs P G v))) (missCode Z k) ↔
        Miss (extension P G) k L (pair I F) x := by
    refine (miss_spec Z Z' k ((h.cons cm).cons xm)).trans ?_
    change Miss _ _ (readArgs P G v 0) (pair I F) x ↔ _
    rw [e₀]
  exact a.obstructions.retrieve B hv g l miss (produce_miss Z' m im fm fam small) p pg

/-- The three tables are constructed independently of the actual filter. -/
def Operations (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (k : Kind) (L t : ZFSet.{u}) :=
  ∀ A : Code P, ∃ lm : L ∈ M, ∃ tm : t ∈ M, ∃ om : ({∅} : ZFSet.{u}) ∈ M,
    ∃ C R U S V T W, Tables B lm tm om k A C R U S V T W ∧ Serves A G k L t R U S V T W

theorem operate (z : CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (g : Generic P G) (one : ({∅} : ZFSet.{u}) ∈ M) (m : NamedMinimum B P G k L t) :
    Operations B P G k L t := by
  obtain ⟨d,l,n,_⟩ := m
  intro A
  obtain ⟨C,R,U,S,V,T,W,a⟩ := prepare_tables B z ac l n one k A
  exact ⟨_,_,_,_,_,_,_,_,_,_,a,a.serve g d⟩

end IU1712.Pairing
end

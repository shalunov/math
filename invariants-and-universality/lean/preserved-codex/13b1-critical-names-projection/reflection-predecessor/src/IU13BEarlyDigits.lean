import IU13BEarlyPairs

/-! A table of triples ((ordinal, digit), condition) records positive
decisions. The name of the row uses only the ground ordinal and table,
not a generic. Every name reads with the same filter. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal
open IU13B.Factor IU13B.Height ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {X i F z : Z}

def Checks (P : InternalForcing M) (F : Z) :=
  ∀ a ∈ range idx ∪ omegaSet, ∀ t, pair a t ∈ F ↔ t = checkName P a

theorem checks (s : Ground) (m : range idx ∈ s.M) : ∃ F ∈ s.M, Checks s.P F := by
  have b := s.B.checkFragment s.P
  obtain ⟨F,mf,c⟩ := checkGraph s.P b (b.union m s.U.omega_mem)
  have corr := CheckFormula.correct s.P b.toGroundBase c.1
  have entry := (CheckFormula.entry s.P corr
    (CheckFormula.canonical s.P b.toGroundBase c)).2.2
  refine ⟨_,mf,fun a ha t => ⟨fun h => (CheckFormula.entry s.P corr h).1,?_⟩⟩
  rintro rfl
  exact entry a ha

def rowName (P : InternalForcing M) (X i : Z) : Z :=
  range fun a : {b : ℕ × P.Conditions // pair (pair i (digit b.1)) b.2.val ∈ X} =>
    pair (checkName P (digit a.val.1)) a.val.2.val

theorem row_iff (P : InternalForcing M) (X i z : Z) :
    z ∈ rowName P X i ↔ ∃ n, ∃ p : P.Conditions,
      pair (pair i (digit n)) p.val ∈ X ∧ z = pair (checkName P (digit n)) p.val := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := mem_range.mp h
    exact ⟨_,_,a.property,rfl⟩
  · rintro ⟨n,p,h,rfl⟩
    exact mem_range.mpr ⟨⟨(n,p),h⟩,rfl⟩

theorem row_hereditary (P : InternalForcing M) (X i : Z) :
    HereditaryName P (rowName P X i) := by
  apply (hereditaryName_iff P _).mpr
  intro z hz
  obtain ⟨n,p,_,rfl⟩ := (row_iff _ _ _ _).mp hz
  exact ⟨_,p,rfl,hereditary_checkName P _⟩

def reads (P : InternalForcing M) (G : Set P.Conditions) (X : Z) (i : Index) : C :=
  fun n => decide (∃ p ∈ G, pair (pair (idx i) (digit n)) p.val ∈ X)

theorem reads_at (P : InternalForcing M) (G : Set P.Conditions) (X : Z) (i : Index) (n : ℕ) :
    reads P G X i n = true ↔ ∃ p ∈ G, pair (pair (idx i) (digit n)) p.val ∈ X :=
  decide_eq_true_iff

theorem row_val {G : Set P.Conditions} (hg : G.Nonempty) (X : Z) (i : Index) :
    val P G (rowName P X (idx i)) = tape (reads P G X i) := by
  apply ZFSet.ext
  intro z
  rw [mem_val]
  constructor
  · rintro ⟨u,p,k,hp,rfl⟩
    obtain ⟨n,q,h,m⟩ := (row_iff _ _ _ _).mp k
    obtain ⟨rfl,l⟩ := pair_inj.mp m
    rw [val_checkName P G hg,mem_tape,reads_at]
    exact ⟨p,hp,by rw [l]; exact h⟩
  · intro h
    obtain ⟨n,rfl⟩ := mem_range.mp (tape_subset _ h)
    obtain ⟨p,hp,k⟩ := (reads_at _ _ _ _ _).mp ((mem_tape _ _).mp h)
    exact ⟨_,p,(row_iff _ _ _ _).mpr ⟨_,p,k,rfl⟩,hp,(val_checkName P G hg _).symm⟩

def Raw (M c X F i z : Z) :=
  ∃ n ∈ omegaSet, ∃ p ∈ c, ∃ t ∈ M,
    pair n t ∈ F ∧ z = pair t p ∧ pair (pair i n) p ∈ X

def Named (M c X F i u : Z) :=
  ∀ z ∈ M, z ∈ u ↔ Raw M c X F i z

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def raw (ω c X F i z : Tm) : Fm :=
  Eb ω fun n => Eb c fun p => exm fun t => both (member (op n t) F)
    (both (equal z (op t p)) (member (op (op i n) p) X))
def named (ω c X F i u : Tm) : Fm :=
  allm fun z => equiv (member z u) (raw ω c X F i z)
def chooseBit : Formula :=
  raw (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6
theorem chooseBit_ok : chooseBit.Scoped 6 := by decide
end Form

theorem raw_iff (s : Ground) (f : Checks s.P F) (X i z : Z) :
    Raw s.M s.P.carrier X F i z ↔ z ∈ rowName s.P X i := by
  rw [row_iff]
  constructor
  · rintro ⟨a,ha,p,hp,t,_,k,rfl,h⟩
    have eq := (f a (mem_union.mpr (.inr ha)) t).mp k
    obtain ⟨n,rfl⟩ := mem_range.mp ha
    exact ⟨_,⟨_,hp⟩,h,by rw [eq]⟩
  · rintro ⟨n,p,h,rfl⟩
    have m := checkName_mem s.P (s.B.checkFragment s.P) (s.nat n)
    exact ⟨_,mem_omegaSet n,_,p.property,_,m,
      (f _ (mem_union.mpr (.inr (mem_omegaSet n))) _).mpr rfl,rfl,h⟩

theorem row_name_mem (s : Ground) (sep : Separates s.M) (mf : F ∈ s.M)
    (f : Checks s.P F) (mx : X ∈ s.M) (mi : i ∈ s.M) : rowName s.P X i ∈ s.M := by
  have cv : Params s.M [i,F,X,s.P.carrier,omegaSet] :=
    cons (cons (cons (cons (cons (by simp [Params]) s.U.omega_mem) s.P.carrier_mem) mx) mf) mi
  have b := s.B.checkFragment s.P
  let T := prod (sUnion (sUnion F)) s.P.carrier
  have mt : T ∈ s.M := b.prod (b.sUnion (b.sUnion mf)) s.P.carrier_mem
  have cut' : DecisionFormula.Separate s.M T (Raw s.M s.P.carrier X F i) :=
    cut s.P s.B sep _ cv _ Form.chooseBit_ok mt
  obtain ⟨D,md,d⟩ := cut'
  have eq : rowName s.P X i = D := by
    apply ZFSet.ext
    intro z
    rw [← raw_iff s f]
    constructor
    · intro h
      have l : z ∈ T := by
        obtain ⟨_,_,_,hp,_,_,k,rfl,_⟩ := h
        exact pair_mem_prod.mpr ⟨snd_bound k,hp⟩
      exact (d z (s.P.down mt l)).mpr ⟨l,h⟩
    · exact fun h => ((d z (s.P.down md h)).mp h).2
  rwa [eq]

theorem named_iff (s : Ground) (sep : Separates s.M) (mf : F ∈ s.M)
    (f : Checks s.P F) (mx : X ∈ s.M) (mi : i ∈ s.M) (mz : z ∈ s.M) :
    Named s.M s.P.carrier X F i z ↔ z = rowName s.P X i := by
  have m := row_name_mem s sep mf f mx mi
  constructor
  · exact fun h => ZFSet.ext fun e =>
      ⟨fun k => (raw_iff s f _ _ _).mp ((h e (s.P.down mz k)).mp k),
       fun k => (h e (s.P.down m k)).mpr ((raw_iff s f _ _ _).mpr k)⟩
  · rintro rfl e _
    exact (raw_iff s f _ _ _).symm

end IU13B.Early

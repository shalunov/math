import ExactTable

/-! Ground generation and the reduction for the unchanged producer family.
There is no assumption about which ambient cardinals are cardinals of M. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

variable {J₀ : ZFSet.{u}}

theorem ground_generator (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (hyp : Hyp M D L) (nf : ¬ Fixed M L)
    {R A : ZFSet.{u}} (roster : Roster M D L R A)
    (row : V ∈ R) :
    ∃ a b U T E J X Y, IndexData M L a b ∧ U ∈ R ∧ Wide b L U ∧
      (Wide b L V → U = V) ∧ Data M D L U T E J X Y ∧
      (∀ S, S ∈ A ↔ S ∈ M ∧ S ⊆ D) ∧
      ∀ S ∈ A, Table M D L U S T E (selected D L T S) := by
  have W := spaceFrom B down hyp.index
  obtain ⟨hv,s⟩ := (roster.rows.2 _).mp row
  obtain ⟨a,b,ix⟩ := index_data W hyp.bound hyp.singular.1.1.1 nf
  obtain ⟨U,hu,scale,wide,same⟩ := widen W hyp hv s ix.2.1
  obtain ⟨T,E,J,X,Y,d⟩ := Native.prepare W hyp.index hyp.bound hyp.singular.1.1.1 hu scale
  exact ⟨a,b,U,T,E,J,X,Y,ix,(roster.rows.2 _).mpr ⟨hu,scale⟩,wide,same,d,roster.choices.2,
    fun S hs => ground_table d ⟨S,(roster.choices.2 _).mp hs⟩⟩

/-- A ground enumeration and the code of each individual range, and the
actual coded functions, all evaluated by this particular generic. -/
def LadderNames (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    {C : Set (Set.Iic δ)} (F : System C) : Prop :=
  Old B P G (closedSet C) ∧ Old B P G (bundle F) ∧ Old B P G (siteSet (unionSites F)) ∧
  ∀ p : Tip C, Old B P G (strand (F p)) ∧ ∃ f, Old B P G f ∧
    CodedLadder (closedSet C) (ord p.val.val) f ∧
    ∀ n : ℕ, pair (ord n) (ord ((F p).atN n)) ∈ f

theorem same_sequence (p : Tip C) (F : System C)
    (lad : CodedLadder (closedSet C) (ord p.val.val) f)
    (ran : ∀ y, y ∈ strand (F p) ↔ ImageOn f y) (n : ℕ) :
    pair (ord n) (ord ((F p).atN n)) ∈ f := by
  obtain ⟨φ,hφ⟩ := read_omega lad.1.1
  have inc : StrictMono φ := by
    intro m n lt
    have mn : (m : Ordinal.{u}) < n := by exact_mod_cast lt
    exact order_code.mp ((lad.2 _ (nat_in n) _ (order_code.mpr (hφ n).1) (hφ n).2).1
      _ (order_code.mpr mn) _ (order_code.mpr (hφ m).1) (hφ m).2)
  have eq : Set.range (F p).atN = Set.range φ := by
    ext x
    constructor
    · rintro ⟨m,rfl⟩
      obtain ⟨i,hi,k⟩ := (ran _).mp (ZFSet.mem_range.mpr ⟨m,rfl⟩)
      obtain ⟨j,rfl⟩ := (natural _).mp hi
      exact ⟨j,ord_unique ((lad.1.1.2 _ hi).unique (hφ j).2 k)⟩
    · rintro ⟨m,rfl⟩
      obtain ⟨j,e⟩ := ZFSet.mem_range.mp ((ran _).mpr ⟨_,nat_in m,(hφ m).2⟩)
      exact ⟨j,ord_unique e⟩
  have unique {u v : ℕ → Ordinal.{u}} (a : StrictMono u) (b : StrictMono v)
      (same : Set.range u = Set.range v) : ∀ n, u n = v n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain ⟨m,e⟩ := (show u k ∈ Set.range v from same ▸ Set.mem_range_self _)
      obtain ⟨l,d⟩ := (show v k ∈ Set.range u from same.symm ▸ Set.mem_range_self _)
      apply le_antisymm
      · have kl : k ≤ l := by
          by_contra! lt
          exact (b lt).ne ((ih _ lt).symm.trans d)
        exact (a.monotone kl).trans_eq d
      · have km : k ≤ m := by
          by_contra! lt
          exact (a lt).ne ((ih _ lt).trans e)
        exact (b.monotone km).trans_eq e
  rw [unique (F p).increasing inc eq n]
  exact (hφ n).2

theorem read_ladders {P : InternalForcing M} {G : Set P.Conditions} (B : GroundZF M)
    (g : Generic P G) (hd : ord δ ∈ M) (hc : GroundClosed M C)
    (F : System C) (m : CodedSystem M F) : LadderNames B P G F := by
  refine ⟨old B g hc.1,old B g m.1,old B g (inverse_mem (ground_space P B) hd m.1),?_⟩
  intro p
  obtain ⟨f,fm,h,k⟩ := m.2 p
  exact ⟨old B g (P.down m.1 (ZFSet.mem_range.mpr ⟨p,rfl⟩)),f,old B g fm,h,same_sequence p F h k⟩

theorem ground_characterization (hyp : Hyp M (ord δ) L) (d : Data M (ord δ) L V T E J₀ X Y)
    (C : Set (Set.Iic δ)) :
    (∃ S : Input M (ord δ), accumulation (decode S) = C) ↔ GroundClosed M C := by
  constructor
  · rintro ⟨S,rfl⟩
    have mem : siteSet (decode S) ∈ M := by rw [exact_sites]; exact S.property.1
    exact forward_ground d.space hyp.index ⟨_,mem⟩
  · intro h
    obtain ⟨F,m⟩ := collect_ladders d.space hyp d.scale h
    refine ⟨from_ladders d.space d.dom F m.1,?_⟩
    rw [decoded_union]
    exact reconstruct (admissible d.space (code_mem d.space d.dom (width hyp d.scale)) h) F

end ClosedSites.Shared
end

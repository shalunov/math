import NerveLaw

/-! One exceptional code for every finite question. Internal bounded
subsets are used so that only one model-coded sequence rule is needed. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open scoped Classical
variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}
variable {S : J → Finset I}

def headSet (K : ListIndex Z J) (n : ℕ) : Finset J :=
  ((Finset.range n).finite_toSet.preimage K.embed.injOn).toFinset

theorem mem_head (j : J) (n : ℕ) : j ∈ headSet K n ↔ K.slot j < n := by
  simp [headSet]

def bounded (K : ListIndex Z J) (n : ℕ) (b : Sub M K.box.set) :=
  (headSet K n).filter (fun j => K.box.c j ∈ b.val)

theorem finite_index (K : ListIndex Z J) (u : Finset J) :
    ∃ n b, bounded K n b = u := by
  obtain ⟨s,hs,e⟩ := (dfinite (K:=K) (j:=id) (V.self K.box) u).set
  have sub : s ⊆ K.box.set := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := (e _).mp ht
    exact (K.box.spec _).mpr ⟨j,rfl⟩
  refine ⟨u.sup K.slot + 1,⟨s,hs,sub⟩,?_⟩
  ext j
  rw [bounded,Finset.mem_filter,mem_head]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨i,hi,k⟩ := (e _).mp h
    exact K.inj k ▸ hi
  · exact fun h => ⟨Nat.lt_succ_of_le (Finset.le_sup h),(e _).mpr ⟨j,h,rfl⟩⟩

theorem dhit (sup : Supports a F S) {u : α → Finset J}
    (hu : D (A.prod K.box) (fun p => p.2 ∈ u p.1)) : D A (fun p => Hit S (u p)) := by
  let B := A.prod L.box
  have j := V.snd B K.box
  have hi := sup.internal.comp (B:=B.prod K.box) (r:=fun p => (p.2,p.1.2))
    (j.pairing ((V.snd A L.box).up _))
  have hk := hu.comp (B:=B.prod K.box) (r:=fun p => (p.1.1,p.2))
    (((V.fst A L.box).up _).pairing j)
  exact D.some L.box (D.each K.box (hk.imp hi))

theorem simultaneous (Q : FairRules Z) (sup : Supports a F S) :
    Full fun x => ∀ u : Finset J, u.Nonempty → (Hit S u ↔ Witness a F u x) := by
  let B := (N Z).prod (Re Z)
  let G := K.box.sub
  let A := B.prod G
  let u (p : (ℕ × R M) × Sub M K.box.set) := bounded K p.1.1 p.2
  let good (x : R M) (s : Finset J) := s.Nonempty → (Hit S s ↔ Witness a F s x)
  let p (z : ℕ × R M) := ∀ b : Sub M K.box.set, good z.2 (bounded K z.1 b)
  have h : D B p := by
    have hn : Num B Prod.fst := V.fst _ _
    have hk := V.snd A K.box
    have hm : D (A.prod K.box) (fun v => v.2 ∈ u v.1) := by
      have hj := K.numbered.comp (f:=Prod.snd) hk
      apply ((hj.lt ((hn.up _).up _)).and (hk.mem ((V.snd B G).up _))).congr
      intro v
      simp only [u,bounded,Finset.mem_filter,mem_head]
      rfl
    have hv := (vvector a F).comp (B:=A) (r:=fun v => v.1.2)
      ((V.snd (N Z) (Re Z)).up G)
    have d := dread a F Q (A:=A) (u:=u) (b:=fun v => vector a F v.1.2) hm hv
    have e := (D.some K.box hm).imp ((dhit sup (u:=u) hm).iff d)
    apply (D.each G e).congr
    intro z
    exact forall_congr' fun b => imp_congr_right fun _ => iff_congr Iff.rfl (read_vector a F _ _)
  have t : ∀ n, Full (fun x => p (n,x)) := by
    intro n
    have z : ∀ s ∈ (headSet K n).powerset, Full (fun x => good x s) := by
      intro s _
      by_cases hs : s.Nonempty
      · exact (finite_criterion Q sup s hs).mono fun _ e _ => e
      · exact full_of_all Z fun _ c => (hs c).elim
    apply (full_finite Z _ (f:=fun s x => good x s) z).mono
    exact fun _ e b => e (bounded K n b) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  apply (Q.sequence h t).mono
  intro x hx s
  obtain ⟨n,b,rfl⟩ := finite_index K s
  exact hx n b

end IU223

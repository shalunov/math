import Directed.FamilySplit
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}
variable {D : Real M → Prop} {F : Real M → Real M}

/-- The degree assertion for the actual set, independent of the tape
and order chosen in a local lift. -/
def SliceResult (J : Real M → M.obj) (B : Real M) :=
  ∃ K, Support J B K ∧ AE (fun x => ∀ y, M.mem (degree y) (J (join B x)) →
    ¬ M.mem (degree y) K → TLe (join B x) y)

theorem from_rows (p : Support J B K)
    (r : Rows B k F (fun x => Residual (J (join B x)) K k (F x)))
    (q : AE (Dominates B k F)) : SliceResult J B := by
  refine ⟨K,p,(r.full.both q).mono ?_⟩
  rintro x ⟨t,h⟩ y a b
  obtain ⟨i,l,u⟩ := (t.mem _).mp ⟨a,b⟩
  exact (h i l).trans ((degree_eq _ _).mp u).1

theorem positive_width (r : Rows B k F D) (w : ¬AE (Dominates B k F)) :
    0 < k := by
  apply Classical.byContradiction
  intro p
  exact w (r.full.mono fun _ _ i a => (p (Sle.mp (ll (monoS (zle i)) (Sle.mpr a)))).elim)

/-- Failure retains the actual Borel code, the simultaneous atom set
and positive mass in one order of disintegration, with the same
matching obstruction for every computable mask. No atomlessness
claim on an individual conditional slice is made. -/
theorem slice_alternative (ad : AD M) (g : Family J) (B : Real M) :
    SliceResult J B ∨
      ∃ (K : M.obj) (k : N M) (F : Real M → Real M) (C : Real M),
        Support J B K ∧ (∀ d, M.mem d K ↔ Positive (fun x => M.mem d (J (join B x)))) ∧
        0 < k ∧ (∀ x, Reads C x (F x)) ∧ Diffuse k F ∧
        let L := fun x => Residual (J (join B x)) K k (F x)
        Rows B k F L ∧ ∃ rev, Positive (FailedSection B k F L rev) := by
  obtain ⟨K,k,F,C,p,h,v,r,d⟩ := finite_lift ad g B
  apply or_iff_not_imp_left.mpr
  intro m
  have l := mt (from_rows p r) m
  exact ⟨K,k,F,C,p,h,positive_width r l,v,d,r,(r.split ad).resolve_left l⟩

/-- Attach a single actual representative to every column. -/
def repeatRow (X : Real M) := tape (fun i => bit X (hi i))

theorem repeatD (v : RV A x) : RV A (fun w => repeatRow (x w)) := by
  apply FnV.tape
  exact bitD v.up (Num.norm (V.last A)).hi

theorem repeated (X : Real M) (i : N M) : column (repeatRow X) i = X := by
  have a : Inside (fun j => bit X (hi j)) :=
    graph_exists (bitD (RV.const X) (Num.norm (V.root M)).hi)
  exact Real.by_bit fun j => by rw [column_bit,repeatRow,a.bit_tape,hi_cp,bit_bool]

def point (J : Real M → M.obj) (X : Real M) := M.pair (J X) (J X)

theorem point_mem (d : M.obj) : M.mem d (point J X) ↔ d = J X :=
  (M.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩

theorem singleton_family (g : DegreeMap J) : Family (point J) := by
  refine ⟨?_,?_,fun x y e => by rw [point,point,g.2.2 _ _ e]⟩
  · let a := g.1.graph (RV.view (V.root M))
    obtain ⟨o,t⟩ := replace (M.power M.omega) ((V.root M).ord (a.pair a))
    refine ⟨o,fun z => (t z).trans ?_⟩
    constructor
    · rintro ⟨v,h,rfl⟩
      let x : Real M := ⟨v,(M.power_spec _ _).mp h⟩
      exact ⟨x,by change M.ordered x.v (point J (view M x.v)) = _;rw [view_eq]⟩
    rintro ⟨x,rfl⟩
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq];rfl⟩
  intro x
  obtain ⟨y,h⟩ := g.2.1 x
  refine ⟨S 0,repeatRow y,?_,?_⟩
  · intro i a j b _
    exact anti (ll (ltS.mp a) (zle j)) (ll (ltS.mp b) (zle i))
  intro d
  rw [point_mem,h]
  constructor
  · rintro rfl
    exact ⟨0,next _,by rw [repeated]⟩
  rintro ⟨i,_,rfl⟩
  rw [repeated]

end Labels

end Directed

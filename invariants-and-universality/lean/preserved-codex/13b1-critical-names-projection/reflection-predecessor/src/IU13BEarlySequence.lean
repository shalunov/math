import IU13BEarlyDigits

/-! A single hereditary name for the sequence of pairs. The positive
decisions are in the ground. No Replacement in the extension is used. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal
open IU13B.Factor IU13B.Height IU13B.Outer ZFSet
variable {M : Z} {P : InternalForcing M} {X Y F z : Z}

def record (P : InternalForcing M) (X Y : Z) (i : Index) :=
  ordered P (checkName P (idx i)) (ordered P (rowName P X (idx i)) (rowName P Y (idx i)))

def Record (M c X Y F i z : Z) :=
  ∃ a ∈ M, ∃ u ∈ M, ∃ v ∈ M, ∃ w ∈ M, pair i a ∈ F ∧ Named M c X F i u ∧
    Named M c Y F i v ∧ Ordered M c u v w ∧ Ordered M c a w z

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
def record : Formula :=
  (fun (ω c X Y F z i : Tm) => exm fun a => exm fun u => exm fun v => exm fun w =>
    both (member (op i a) F) (both (named ω c X F i u)
      (both (named ω c Y F i v) (both (paired c u v w) (paired c a w z)))))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) (bound 6) 7
theorem record_ok : record.Scoped 7 := by decide
end Form

theorem record_spec (s : Ground) (sep : Separates s.M) (m : range idx ∈ s.M)
    (mf : F ∈ s.M) (f : Checks s.P F) (mx : X ∈ s.M) (my : Y ∈ s.M) (i : Index) :
    record s.P X Y i ∈ s.M ∧ ∀ z ∈ s.M,
      Record s.M s.P.carrier X Y F (idx i) z ↔ z = record s.P X Y i := by
  have hi : idx i ∈ range idx := mem_range.mpr ⟨i,rfl⟩
  have mi := s.P.down m hi
  have ma := checkName_mem s.P (s.B.checkFragment s.P) mi
  have mu := row_name_mem s sep mf f mx mi
  have mv := row_name_mem s sep mf f my mi
  have mw := ordered_mem s mu mv
  have a := f (idx i) (mem_union.mpr (.inl hi))
  refine ⟨ordered_mem s ma mw,fun z mz => ?_⟩
  constructor
  · rintro ⟨b,mb,u,hu,v,hv,w,hw,k,l,r,e,t⟩
    rw [(ordered_iff s mb hw mz).mp t,(ordered_iff s hu hv hw).mp e,
      (named_iff s sep mf f mx mi hu).mp l,(named_iff s sep mf f my mi hv).mp r,(a b).mp k]
    rfl
  · rintro rfl
    exact ⟨_,ma,_,mu,_,mv,_,mw,(a _).mpr rfl,(named_iff s sep mf f mx mi mu).mpr rfl,
      (named_iff s sep mf f my mi mv).mpr rfl,(ordered_iff s mu mv mw).mpr rfl,
      (ordered_iff s ma mw mz).mpr rfl⟩

theorem records_mem (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) (mx : X ∈ s.M) (my : Y ∈ s.M) :
    range (record s.P X Y) ∈ s.M := by
  obtain ⟨F,mf,f⟩ := checks s m
  have cv : Params s.M [F,Y,X,s.P.carrier,omegaSet] :=
    cons (cons (cons (cons (cons (by simp [Params]) s.U.omega_mem) s.P.carrier_mem) mx) my) mf
  have k := record_spec s sep m mf f mx my
  exact indexed_replacement s rep m cv _ Form.record_ok (fun i => (k i).1) fun i => (k i).2

def sequenceName (P : InternalForcing M) (X Y : Z) :=
  prod (range (record P X Y)) P.carrier

theorem sequence_hereditary (P : InternalForcing M) (X Y : Z) :
    HereditaryName P (sequenceName P X Y) := by
  apply (hereditaryName_iff P _).mpr
  intro e he
  obtain ⟨a,ha,p,hp,rfl⟩ := mem_prod.mp he
  obtain ⟨i,rfl⟩ := mem_range.mp ha
  exact ⟨_,⟨_,hp⟩,rfl,ordered_name (hereditary_checkName P _)
    (ordered_name (row_hereditary P _ _) (row_hereditary P _ _))⟩

theorem sequence_val {G : Set P.Conditions} (hg : G.Nonempty) (X Y : Z) :
    val P G (sequenceName P X Y) = sequenceSet (reads P G X) (reads P G Y) := by
  have eq (i : Index) : val P G (record P X Y i) =
      pair (idx i) (pair (tape (reads P G X i)) (tape (reads P G Y i))) := by
    rw [record,ordered_val hg,ordered_val hg,val_checkName P G hg,row_val hg,row_val hg]
  apply ZFSet.ext
  intro z
  rw [mem_val,sequenceSet,mem_range]
  constructor
  · rintro ⟨a,p,k,_,rfl⟩
    obtain ⟨i,rfl⟩ := mem_range.mp (pair_mem_prod.mp k).1
    exact ⟨i,(eq i).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp⟩ := hg
    exact ⟨_,p,pair_mem_prod.mpr ⟨mem_range.mpr ⟨i,rfl⟩,p.property⟩,hp,(eq i).symm⟩

theorem sequence_name (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) (mx : X ∈ s.M) (my : Y ∈ s.M) :
    sequenceName s.P X Y ∈ s.M ∧ HereditaryName s.P (sequenceName s.P X Y) ∧
      ∀ G, Generic s.P G →
        val s.P G (sequenceName s.P X Y) = sequenceSet (reads s.P G X) (reads s.P G Y) :=
  ⟨(s.B.checkFragment s.P).prod (records_mem s sep rep m mx my) s.P.carrier_mem,
    sequence_hereditary _ _ _,fun _ hg => sequence_val hg.nonempty X Y⟩

theorem sequence_mem_of_decisions (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) (mx : X ∈ s.M) (my : Y ∈ s.M)
    {G : Set s.P.Conditions} (hg : Generic s.P G) {x y : Index → C}
    (hx : ∀ i n, x i n = true ↔ ∃ p ∈ G, pair (pair (idx i) (digit n)) p.val ∈ X)
    (hy : ∀ i n, y i n = true ↔ ∃ p ∈ G, pair (pair (idx i) (digit n)) p.val ∈ Y) :
    sequenceSet x y ∈ extension s.P G := by
  have a : x = reads s.P G X := by
    funext i n
    exact Bool.eq_iff_iff.mpr ((hx i n).trans (reads_at _ _ _ _ _).symm)
  have b : y = reads s.P G Y := by
    funext i n
    exact Bool.eq_iff_iff.mpr ((hy i n).trans (reads_at _ _ _ _ _).symm)
  obtain ⟨mt,ht,e⟩ := sequence_name s sep rep m mx my
  rw [a,b]
  exact (mem_extension _ _ _).mpr ⟨_,mt,ht,(e G hg).symm⟩

end IU13B.Early

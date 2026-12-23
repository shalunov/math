module
public import HolyCountableSplittingExact

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem holy_copy_all_below {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] {G : SimpleGraph V} {f : V ≃ W}
    (hf : HolyLotiStar G f) (v : V)
    (h : G.neighborSet v ⊆ Set.Iio v) : ∀ x ∈ G.neighborSet v, f x < f v := by
  have he : G.neighborSet v ∩ Set.Ioi v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => (h hx.1).not_ge hx.2.le
  have hz : typeLT ((f '' G.neighborSet v) ∩ Set.Ioi (f v) : Set W) = 0 :=
    (hf v).2.trans ((holy_type_set_congr he).trans (by simp))
  have hEmpty := (Ordinal.type_eq_zero_iff_isEmpty (r := (· < ·))).mp hz
  intro x hx
  refine lt_of_le_of_ne (le_of_not_gt (fun hh => ?_)) (fun h' => (G.loopless.irrefl v) (f.injective h' ▸ hx))
  exact hEmpty.false (⟨f x,⟨⟨x,hx,rfl⟩,hh⟩⟩)

theorem holyCount_copy_later_witness {I W : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder W] [WellFoundedLT W] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) {f : HolyCountVertex I ≃ W}
    (hf : HolyLotiStar (holyCountGraph e s) f) :
    (∀ n, f (holyCountA t.val.1 n) < f (holyCountP t.val.1 (e t.val))) ∧
    ∃ n, f (holyCountP t.val.1 (e t.val)) < f (holyCountA t.val.2 (s (t.val.1,n))) := by
  let v := holyCountP t.val.1 (e t.val)
  let q : HolyCountVertex I := holyCountQ (e t.val)
  have hLow := holy_copy_all_below hf v (holyCount_p_neighbors_below e s t)
  have hp : q ∈ (holyCountGraph e s).neighborSet v := by
    rw [holyCount_p_neighbors]
    exact Set.mem_insert _ _
  refine ⟨fun n => hLow _ ?_,?_⟩
  · rw [holyCount_p_neighbors]
    exact Set.mem_insert_of_mem _ ⟨n,rfl⟩
  · let U := (f '' (holyCountGraph e s).neighborSet q) ∩ Set.Ioi (f q)
    have hU : typeLT U = Ordinal.omega0.{u} :=
      (hf q).2.trans ((holy_type_set_congr (Set.inter_eq_left.mpr (holyCount_q_neighbors_above e s t))).trans
        (holyCount_q_full_type e s t))
    have hNo : NoMaxOrder U :=
      isSuccPrelimit_type_lt_iff.mp (hU.symm ▸ Ordinal.isSuccLimit_omega0.isSuccPrelimit)
    have hv' : (holyCountGraph e s).Adj q v :=
      SimpleGraph.Adj.symm (show (holyCountGraph e s).Adj v q from hp)
    have hv : f v ∈ U := ⟨⟨v,hv',rfl⟩,hLow q hp⟩
    obtain ⟨⟨y,hy⟩,hvy⟩ := exists_gt (⟨f v,hv⟩ : U)
    obtain ⟨⟨z,hz,rfl⟩,_⟩ := hy
    rw [holyCount_q_neighbors] at hz
    rcases Set.mem_insert_iff.mp hz with hz | ⟨n,rfl⟩
    · have hlt : f v < f z := hvy
      exact False.elim (hlt.ne (congrArg f hz).symm)
    · exact ⟨n,hvy⟩

abbrev holyRank {W : Type u} [LinearOrder W] [WellFoundedLT W] (w : W) : Ordinal.{u} :=
  Ordinal.typein (fun (a b : W) => a < b) w

theorem holyRank_lt_type {W : Type u} [LinearOrder W] [WellFoundedLT W] (w : W) :
    holyRank w < typeLT W :=
  Ordinal.typein_lt_type (fun (a b : W) => a < b) w

theorem holyRank_strictMono {W : Type u} [LinearOrder W] [WellFoundedLT W] :
    StrictMono (@holyRank W _ _) := fun _ _ h =>
  (Ordinal.typein_lt_typein (fun (a b : W) => a < b)).mpr h

def holyCountBlockRankSup {I W : Type u} [LinearOrder W] [WellFoundedLT W]
    (f : HolyCountVertex I ≃ W) (i : I) : Ordinal.{u} :=
  ⨆ n : HolyOmega.{u}, holyRank (f (holyCountA i n))

theorem holyCountBlockRankSup_le {I W : Type u} [LinearOrder W] [WellFoundedLT W]
    (f : HolyCountVertex I ≃ W) (i : I) : holyCountBlockRankSup f i ≤ typeLT W :=
  ciSup_le' (fun _ => (holyRank_lt_type _).le)

theorem holyCountBlockRankSup_strict {I W : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder W] [WellFoundedLT W] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) {f : HolyCountVertex I ≃ W}
    (hf : HolyLotiStar (holyCountGraph e s) f) :
    StrictMono (holyCountBlockRankSup f) := by
  intro i j hij
  let t : HolyEarlier I := ⟨(i,j),hij⟩
  obtain ⟨hp,⟨n,hq⟩⟩ := holyCount_copy_later_witness e s t hf
  let v := holyRank (f (holyCountP i (e (i,j))))
  have h1 : holyCountBlockRankSup f i ≤ v :=
    ciSup_le' (fun m => (holyRank_strictMono (hp m)).le)
  have h2 : v < holyRank (f (holyCountA j (s (i,n)))) :=
    holyRank_strictMono hq
  have hb : BddAbove (Set.range (fun n : HolyOmega.{u} => holyRank (f (holyCountA j n)))) :=
    ⟨typeLT W,fun _ ⟨_,h⟩ => h ▸ (holyRank_lt_type _).le⟩
  exact (h1.trans_lt h2).trans_le (le_ciSup hb (s (i,n)))

theorem holyCount_copy_type_lower {I W : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder W] [WellFoundedLT W] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) {f : HolyCountVertex I ≃ W}
    (hf : HolyLotiStar (holyCountGraph e s) f) :
    typeLT I ≤ Order.succ (typeLT W) := by
  let E (i : I) : (Order.succ (typeLT W)).ToType :=
    Ordinal.ToType.mk ⟨holyCountBlockRankSup f i,Order.lt_succ_iff.mpr (holyCountBlockRankSup_le f i)⟩
  have hE : StrictMono E := fun _ _ h => Ordinal.ToType.mk.strictMono (holyCountBlockRankSup_strict e s hf h)
  exact (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·)) E hE).ordinal_type_le.trans_eq
    (Ordinal.type_toType _)

#print axioms holyCount_copy_later_witness
#print axioms holyCount_copy_type_lower
end
end IU.Root.Ch17.JointGroups

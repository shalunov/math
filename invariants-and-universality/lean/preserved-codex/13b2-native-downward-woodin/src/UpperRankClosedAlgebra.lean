import UpperRankElementaryOps
import RelayExtenderRankRosterNative

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj} (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "S" => rankSets h v

private theorem domain_of_pair (J : (V).obj) {x y : M.obj}
    (p : M.atPair J.val x y) : M.mem x (M.app H κ) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have t := tr _ J.property _ p
  have xy := tr _ t _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ xy _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

/-- An actual closed comparison relation in the rank segment is also
closed in the ambient model, including all its internal natural arities. -/
theorem ambient_closed_of_rank {n X Y U W J : (V).obj}
    (cu : codes M n.val X.val U.val) (cw : codes M n.val Y.val W.val)
    (c : Closed V n X Y U W J) :
    Closed M n.val X.val Y.val U.val W.val J.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro i j hi hj D E ax
    let i' : (V).obj := ⟨i,tr _ n.property _ hi⟩
    let j' : (V).obj := ⟨j,tr _ n.property _ hj⟩
    have sd : M.sub D U.val := fun s hs => ax.elim
      (fun l => (l.1 s |>.mp hs).1) (fun l => (l.1 s |>.mp hs).1)
    have se : M.sub E W.val := fun s hs => ax.elim
      (fun l => (l.2 s |>.mp hs).1) (fun l => (l.2 s |>.mp hs).1)
    let D' : (V).obj := ⟨D,rank_subset_mem v U.property sd⟩
    let E' : (V).obj := ⟨E,rank_subset_mem v W.property se⟩
    have rx : (atom V U D' i' j' True ∧ atom V W E' i' j' True) ∨
        (atom V U D' i' j' False ∧ atom V W E' i' j' False) :=
      ax.elim (fun ⟨a,b⟩ => .inl ⟨(atom_iff h v (i := i') (j := j') cu hi hj True).mpr a,
        (atom_iff h v (i := i') (j := j') cw hi hj True).mpr b⟩)
        (fun ⟨a,b⟩ => .inr ⟨(atom_iff h v (i := i') (j := j') cu hi hj False).mpr a,
          (atom_iff h v (i := i') (j := j') cw hi hj False).mpr b⟩)
    exact c.atoms i' j' hi hj D' E' rx
  · intro D E de P Q p q
    let D' : (V).obj := ⟨D,domain_of_pair h v J de⟩
    let E' : (V).obj := ⟨E,pair_range_in h v J de⟩
    let P' : (V).obj := ⟨P,rank_subset_mem v U.property (fun s hs => (p s).mp hs |>.1)⟩
    let Q' : (V).obj := ⟨Q,rank_subset_mem v W.property (fun s hs => (q s).mp hs |>.1)⟩
    exact c.neg D' E' de P' Q' ((minus_iff h v U D' P').mpr p) ((minus_iff h v W E' Q').mpr q)
  · intro D E P Q de pq L R l r
    let D' : (V).obj := ⟨D,domain_of_pair h v J de⟩
    let E' : (V).obj := ⟨E,pair_range_in h v J de⟩
    let P' : (V).obj := ⟨P,domain_of_pair h v J pq⟩
    let Q' : (V).obj := ⟨Q,pair_range_in h v J pq⟩
    let L' : (V).obj := ⟨L,rank_subset_mem v D'.property (fun s hs => (l s).mp hs |>.1)⟩
    let R' : (V).obj := ⟨R,rank_subset_mem v E'.property (fun s hs => (r s).mp hs |>.1)⟩
    exact c.conj D' E' P' Q' de pq L' R' ((meet_iff h v D' P' L').mpr l)
      ((meet_iff h v E' Q' R').mpr r)
  · intro i hi D E de P Q p q
    let i' : (V).obj := ⟨i,tr _ n.property _ hi⟩
    let D' : (V).obj := ⟨D,domain_of_pair h v J de⟩
    let E' : (V).obj := ⟨E,pair_range_in h v J de⟩
    have sp : M.sub P U.val := fun s hs => by
      obtain ⟨_,_,sl⟩ := (p _).mp hs
      exact (cu _).mpr sl.1
    have sq : M.sub Q W.val := fun s hs => by
      obtain ⟨_,_,sl⟩ := (q _).mp hs
      exact (cw _).mpr sl.1
    let P' : (V).obj := ⟨P,rank_subset_mem v U.property sp⟩
    let Q' : (V).obj := ⟨Q,rank_subset_mem v W.property sq⟩
    exact c.some i' hi D' E' de P' Q' ((project_iff h v n X D' i' P').mpr p)
      ((project_iff h v n Y E' i' Q').mpr q)

/-- Restrict an ambient comparison algebra to its two power carriers.
The comparison remains closed, and all relevant pairs have precisely
their original truth. No ambient element outside the segment is smuggled
into a comparison record. -/
theorem rank_cut_of_ambient_closed {n X Y U W : (V).obj} {J : M.obj}
    (cu : codes V n X U) (cw : codes V n Y W)
    (c : Closed M n.val X.val Y.val U.val W.val J) :
    ∃ K : (V).obj, Closed V n X Y U W K ∧
      ∀ D E : (V).obj, (V).atPair K D E ↔
        M.sub D.val U.val ∧ M.sub E.val W.val ∧ M.atPair J D.val E.val := by
  obtain ⟨C,cp⟩ := M.cartesian (M.power U.val) (M.power W.val)
  have Cr := limit_rank_product_object h v
    (rank_power_mem h v U.property) (rank_power_mem h v W.property) cp
  obtain ⟨F,f⟩ := M.cut C (M.env J) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ t, M.mem t F ↔ M.mem t C ∧ M.mem t J at f
  let K : (V).obj := ⟨F,rank_subset_mem v Cr (fun _ ft => (f _).mp ft |>.1)⟩
  have iff_pair (D E : (V).obj) :
      (V).atPair K D E ↔ M.sub D.val U.val ∧ M.sub E.val W.val ∧ M.atPair J D.val E.val := by
    change M.mem (M.ordered D.val E.val) F ↔ _
    rw [f,cp]
    constructor
    · rintro ⟨⟨d,e,hd,he,eq⟩,j⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ⟨(M.laws.power_spec _ _).mp hd,(M.laws.power_spec _ _).mp he,j⟩
    · rintro ⟨d,e,j⟩
      exact ⟨⟨_,_,(M.laws.power_spec _ _).mpr d,(M.laws.power_spec _ _).mpr e,rfl⟩,j⟩
  have cr := (codes_iff h v n X U).mp cu
  have cs := (codes_iff h v n Y W).mp cw
  refine ⟨K,?_,iff_pair⟩
  constructor
  · intro i j hi hj D E ax
    have ra : (atom M U.val D.val i.val j.val True ∧ atom M W.val E.val i.val j.val True) ∨
        (atom M U.val D.val i.val j.val False ∧ atom M W.val E.val i.val j.val False) :=
      ax.elim (fun ⟨a,b⟩ => .inl ⟨(atom_iff h v cr hi hj True).mp a,
        (atom_iff h v cs hi hj True).mp b⟩)
        (fun ⟨a,b⟩ => .inr ⟨(atom_iff h v cr hi hj False).mp a,
          (atom_iff h v cs hi hj False).mp b⟩)
    have sd : M.sub D.val U.val := fun s hs => ra.elim
      (fun l => (l.1 s |>.mp hs).1) (fun l => (l.1 s |>.mp hs).1)
    have se : M.sub E.val W.val := fun s hs => ra.elim
      (fun l => (l.2 s |>.mp hs).1) (fun l => (l.2 s |>.mp hs).1)
    exact (iff_pair D E).mpr ⟨sd,se,c.atoms _ _ hi hj _ _ ra⟩
  · intro D E de P Q p q
    have pa := (minus_iff h v U D P).mp p
    have qa := (minus_iff h v W E Q).mp q
    exact (iff_pair P Q).mpr ⟨fun s hs => (pa s).mp hs |>.1,
      fun s hs => (qa s).mp hs |>.1,c.neg _ _ ((iff_pair D E).mp de).2.2 _ _ pa qa⟩
  · intro D E P Q de pq L R l r
    have la := (meet_iff h v D P L).mp l
    have ra := (meet_iff h v E Q R).mp r
    obtain ⟨du,ew,de'⟩ := (iff_pair D E).mp de
    have pq' := ((iff_pair P Q).mp pq).2.2
    exact (iff_pair L R).mpr ⟨fun s hs => du _ ((la s).mp hs).1,
      fun s hs => ew _ ((ra s).mp hs).1,c.conj _ _ _ _ de' pq' _ _ la ra⟩
  · intro i hi D E de P Q p q
    have pa := (project_iff h v n X D i P).mp p
    have qa := (project_iff h v n Y E i Q).mp q
    have ps : M.sub P.val U.val := fun s hs => by
      obtain ⟨_,_,sl⟩ := (pa _).mp hs
      exact (cr _).mpr sl.1
    have qs : M.sub Q.val W.val := fun s hs => by
      obtain ⟨_,_,sl⟩ := (qa _).mp hs
      exact (cs _).mpr sl.1
    exact (iff_pair P Q).mpr ⟨ps,qs,c.some _ hi _ _ ((iff_pair D E).mp de).2.2 _ _ pa qa⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

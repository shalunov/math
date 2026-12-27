import IU11121Valuation
import CohenWeakOrdinals16410
/-! Generalized ordinal labels for arbitrary ground-coded orders. The least-label
argument adapts CohenQuotientChoice16410 (public blob 64fe9d1e002a8fbca866b8be26775dadaad253c4).
The label graph here comes from the new arbitrary-order quotient evaluation. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (owner : Presentation R) {G : Set V.obj} (g : Generic R G)

variable {M : Sets.{0}}

def Composed (M : Sets.{0}) : Weak.Relation M :=
  fun s x z => ∃ y, M.atPair (s 0) x y ∧ M.atPair (s 1) y z

theorem dComposed (law : ValOperations M) : Weak.Coded M (Composed M) := by
  intro ι x z
  unfold Composed
  apply Weak.D.some
  exact (Weak.D.atPair law (ι 0+1) (x+1) 0).both (Weak.D.atPair law (ι 1+1) 0 (z+1))

theorem weak_equinum_trans (law : Weak.Fragment M) {A B C : M.obj}
    (ab : M.Equinum A B) (bc : M.Equinum B C) : M.Equinum A C := by
  obtain ⟨f,hf,fi,fo⟩ := ab
  obtain ⟨g,hg,gi,go⟩ := bc
  let s := push f (Weak.env g)
  have total (x) (hx : M.mem x A) : ∃! z, Composed M s x z := by
    have yb := (hf.2 _ hx).1
    refine ⟨M.app g (M.app f x),⟨_,(hf.2 x hx).2,(hg.2 _ yb).2⟩,?_⟩
    rintro z ⟨y,xy,yz⟩
    exact (Weak.weak_map_fields law.toValOperations hg yz).2.2.symm.trans
      (congrArg (M.app g) (Weak.weak_map_fields law.toValOperations hf xy).2.2.symm)
  have bound (x z) (_ : M.mem x A) (h : Composed M s x z) : M.mem z C := by
    obtain ⟨y,_,p⟩ := h
    exact (Weak.weak_map_fields law.toValOperations hg p).2.1
  obtain ⟨d,chart,hchart⟩ := Weak.functional_graph law A C (dComposed law.toValOperations) s total bound
  have dm := chart.toMap law.toValOperations
  have app (x) (hx : M.mem x A) : M.app d x = M.app g (M.app f x) := by
    have p := (hchart x hx _).mpr ⟨_,(hf.2 x hx).2,(hg.2 _ (hf.2 x hx).1).2⟩
    exact chart.app_eq law.toValOperations p
  refine ⟨d,dm,fun x y hx hy e => ?_,fun z hz => ?_⟩
  · exact fi _ _ hx hy (gi _ _ (hf.2 x hx).1 (hf.2 y hy).1
      ((app x hx).symm.trans (e.trans (app y hy))))
  · obtain ⟨y,hy,ey⟩ := go z hz
    obtain ⟨x,hx,ex⟩ := fo y hy
    exact ⟨x,hx,(app x hx).trans ((congrArg (M.app g) ex).trans ey)⟩


/-- Exact arbitrary-component edge readout on the checked image of a
ground function graph; any visible edge has genuine ground endpoints. -/
theorem checked_map_entries {A B f : V.obj} (hf : V.Map f A B)
    (x y : g.Domain) :
    (target owner g).atPair (check owner g f) x y ↔
      ∃ u, V.mem u A ∧ check owner g u = x ∧ check owner g (V.app f u) = y := by
  let E := target owner g
  let law := ops owner g
  change g.mem (E.ordered x y) (check owner g f) ↔ _
  refine (old_members owner g f (E.ordered x y)).trans ⟨?_,?_⟩
  · rintro ⟨r,rf,h⟩
    obtain ⟨u,hu,eq⟩ := hf.1 r rf
    rw [eq,old_ordered owner g] at h
    obtain ⟨ux,uy⟩ := law.ordered_injective h
    exact ⟨u,hu,ux,uy⟩
  · rintro ⟨u,hu,ux,uy⟩
    exact ⟨V.ordered u (V.app f u),(hf.2 u hu).2,
      (old_ordered owner g _ _).trans (congrArg₂ E.ordered ux uy)⟩

theorem actual_label_graph (A : V.obj) :
    ∃ v : g.Domain, ∀ x y,
      (target owner g).atPair v x y ↔ ∃ u, V.mem u A ∧ check owner g u = x ∧ g.name u = y := by
  let E := target owner g
  let law := ops owner g
  obtain ⟨v,hv⟩ := graph_image owner g A
  refine ⟨v,fun x y => ?_⟩
  change g.mem (E.ordered x y) v ↔ _
  refine (hv _).trans (exists_congr fun u => and_congr_right fun _ => ⟨?_,?_⟩)
  · intro e
    exact law.ordered_injective e.symm
  · rintro ⟨e,h⟩
    exact congrArg₂ E.ordered e.symm h.symm

def Candidate (M : Sets.{0}) (f v x i : M.obj) : Prop :=
  ∃ z, M.atPair f z i ∧ M.atPair v z x

theorem dCandidate (law : ValOperations M) (f v x i : Nat) :
    Weak.D M (fun s => Candidate M (s f) (s v) (s x) (s i)) := by
  unfold Candidate
  apply Weak.D.some
  exact (Weak.D.atPair law (f+1) 0 (i+1)).both (Weak.D.atPair law (v+1) 0 (x+1))

def MinimumCandidate (M : Sets.{0}) : Weak.Relation M :=
  fun s x i => Candidate M (s 0) (s 1) x i ∧
    ∀ j, Candidate M (s 0) (s 1) x j → ¬ M.mem j i

theorem dMinimumCandidate (law : ValOperations M) : Weak.Coded M (MinimumCandidate M) := by
  intro ι x i
  unfold MinimumCandidate
  apply Weak.D.both (dCandidate law (ι 0) (ι 1) x i)
  apply Weak.D.every
  exact (dCandidate law (ι 0+1) (ι 1+1) (x+1) 0).imp (Weak.D.atom M 0 (i+1)).neg

theorem unique_minimum_candidate (law : Weak.Fragment M) {k f v x : M.obj}
    (hk : M.Ordinal k) (bound : ∀ j, Candidate M f v x j → M.mem j k)
    (h : ∃ j, Candidate M f v x j) :
    ∃! i, MinimumCandidate M (push f (Weak.env v)) x i := by
  obtain ⟨B,c⟩ := Weak.cut law k (push f (push v (Weak.env x))) _
    (dCandidate law.toValOperations 1 2 3 0)
  have read (j) : M.mem j B ↔ M.mem j k ∧ Candidate M f v x j := c j
  obtain ⟨u,hu⟩ := h
  have uB := (read u).mpr ⟨bound u hu,hu⟩
  obtain ⟨i,ib,min⟩ := law.foundation B (Weak.nonempty_ne law uB)
  obtain ⟨ik,ih⟩ := (read i).mp ib
  have selected : MinimumCandidate M (push f (Weak.env v)) x i :=
    ⟨ih,fun j jh ji => min j ji ((read j).mpr ⟨bound j jh,jh⟩)⟩
  refine ⟨i,selected,fun j hj => ?_⟩
  rcases hk.2.2 j i (bound j hj.1) ik with e|ji|ij
  · exact e
  · exact (selected.2 j hj.1 ji).elim
  · exact (hj.2 i ih ij).elim

/-- Actual same-quotient injection of any represented set into a checked
ground ordinal, in fact a bijection onto a genuine subset of it. -/
theorem ground_labels (x : g.Domain) :
    ∃ k R, (target owner g).Ordinal k ∧ (target owner g).sub R k ∧ (target owner g).Equinum x R := by
  let E := target owner g
  let law := fragment owner g
  revert x
  intro y
  refine Quotient.inductionOn y ?_
  intro a
  obtain ⟨A,tr,cap⟩ := ground_transitive_cover V (BinaryNames.childBound V a)
  obtain ⟨k,hk,f,hf,fi,_⟩ := V.laws.choice A
  obtain ⟨v,vg⟩ := actual_label_graph owner g A
  let κ := check owner g k
  let fc := check owner g f
  let b := g.name a
  let s := push fc (Weak.env (M := E) v)
  have hκ : E.Ordinal κ := old_ordinal owner g hk
  have read (x i : E.obj) : Candidate E fc v x i ↔ ∃ u, V.mem u A ∧
      g.name u = x ∧ check owner g (V.app f u) = i := by
    constructor
    · rintro ⟨z,fz,vz⟩
      obtain ⟨u,hu,uz,ui⟩ := (checked_map_entries owner g hf z i).mp fz
      obtain ⟨w,_,wz,wx⟩ := (vg z x).mp vz
      have uw := check_injective owner g (uz.trans wz.symm)
      exact ⟨u,hu,uw.symm ▸ wx,ui⟩
    · rintro ⟨u,hu,ux,ui⟩
      exact ⟨check owner g u,(checked_map_entries owner g hf _ _).mpr ⟨u,hu,rfl,ui⟩,
        (vg _ _).mpr ⟨u,hu,rfl,ux⟩⟩
  have bound (x i : E.obj) (h : Candidate E fc v x i) : E.mem i κ := by
    obtain ⟨u,hu,_,e⟩ := (read x i).mp h
    exact e ▸ (old_iff owner g _ _).mpr (hf.2 u hu).1
  have exist (x : E.obj) (hx : E.mem x b) : ∃ i, Candidate E fc v x i := by
    obtain ⟨u,p,_,h,eq⟩ := (g.members x a).mp hx
    have uA := tr _ cap u (BinaryNames.childBound_has h)
    exact ⟨_,(read x _).mpr ⟨u,uA,eq,rfl⟩⟩
  have total (x : E.obj) (hx : E.mem x b) : ∃! i, MinimumCandidate E s x i :=
    unique_minimum_candidate law hκ (bound x) (exist x hx)
  obtain ⟨G,chart,edges⟩ := Weak.functional_graph law b κ (dMinimumCandidate law.toValOperations) s total
    (fun x i _ h => bound x i h.1)
  have gm := chart.toMap law.toValOperations
  have inj : E.InjOn G b := by
    intro x y hx hy eq
    have candX := ((edges x hx _).mp (gm.2 _ hx).2).1
    have candY := ((edges y hy _).mp (gm.2 _ hy).2).1
    obtain ⟨u,hu,ux,ui⟩ := (read _ _).mp candX
    obtain ⟨w,hw,wy,wi⟩ := (read _ _).mp candY
    have aeq := check_injective owner g (ui.trans (eq.trans wi.symm))
    exact ux.symm.trans ((congrArg g.name (fi u w hu hw aeq)).trans wy)
  obtain ⟨R,code⟩ := Weak.cut law κ (Weak.env G) (fun e => ∃ z, E.atPair (e 1) z (e 0))
    (Weak.D.some (Weak.D.atPair law.toValOperations 2 0 1))
  have image (i) : E.mem i R ↔ E.mem i κ ∧ ∃ z, E.atPair G z i := code i
  refine ⟨κ,R,hκ,fun i hi => ((image i).mp hi).1,G,⟨gm.1,?_⟩,inj,?_⟩
  · intro z zb
    have old := gm.2 z zb
    exact ⟨(image _).mpr ⟨old.1,z,old.2⟩,old.2⟩
  · intro i hi
    obtain ⟨_,z,entry⟩ := (image i).mp hi
    exact ⟨z,(chart.fields law.toValOperations entry).1,chart.app_eq law.toValOperations entry⟩

/-- Literal Choice field of the original Sets.ZFC structure on the
actual quotient. Each internal set is bijective with
an actual internal ordinal. No quotient choice premise is used. -/
theorem choice (a : (target owner g).obj) :
    ∃ b, (target owner g).Ordinal b ∧ (target owner g).Equinum a b := by
  obtain ⟨k,R,hk,hR,ar⟩ := ground_labels owner g a
  obtain ⟨b,hb,rb⟩ := Weak.subordinal_equinum_ordinal (fragment owner g) hk hR
  exact ⟨b,hb,weak_equinum_trans (fragment owner g) ar rb⟩


end IU11121.Extension

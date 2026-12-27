import CrossStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

def Trace (e : Inclusion M V) (G : Set M.obj) (H : Set V.obj) :=
  ∀ p, Valid M p → (e.j p ∈ H ↔ p ∈ G)

theorem compare_link (e : Inclusion M V) (B : Stock V) (g : Generic (first M) G)
    (h : Generic (first V) H) (tr : Trace e G H) (u : PairOK A s J) (v : PairOK A t K)
    (L : M.obj) :
    Compare (Ext h) (Ext h).omega (C (Ext h)) (F h) ((emb h).j (e.j s))
      ((emb h).j (e.j L)) ((emb h).j (e.j t)) ((emb h).j (e.j K)) ↔
    Compare (Ext g) (Ext g).omega (C (Ext g)) (F g) ((emb g).j s)
      ((emb g).j L) ((emb g).j t) ((emb g).j K) := by
  refine (compare_generic B h (pair_up e B v) _ _).trans
    (Iff.trans ?_ (compare_generic A g v _ _).symm)
  constructor
  · rintro ⟨p,hp,c⟩
    obtain ⟨w,f⟩ := (A.handsets _).mp v.2.1
    obtain ⟨b,hb,l⟩ := meet_inputs g w (finite_count f)
    refine ⟨b,hb,(transferSub e _ _).mp c.1,(transferSub e _ _).mp c.2.1,?_⟩
    intro x hx
    obtain ⟨y,k⟩ := l x hx
    obtain ⟨z,hz,r,m⟩ := c.2.2 _ ((e.mem _ _).mpr hx)
    have eq := unique_value h hp r ((tr _ (g.valid _ hb)).mpr hb) ((e.graph _ _ _).mpr k)
    subst z
    exact ⟨y,(FirstTrace.lift_real e _).mp hz,k,(tests_iff e u v).mp m⟩
  · rintro ⟨p,hp,c⟩
    exact ⟨_,(tr _ (g.valid _ hp)).mpr hp,compare_up e u v c⟩

theorem refreshed (g : Generic (first M) G) (u : PairOK A s J) :
    PairOK (refresh A g) ((emb g).j s) ((emb g).j J) := by
  apply (stock_pair _ _ _).mp
  rw [←(emb g).ordered]
  exact ((emb g).mem _ _).mpr ((stock_pair _ _ _).mpr u)

def Bound {W : ZFCModel.{0}} (P : IU11121.Forcing.Order W.toSets) (x y : W.obj) :=
  ∃ z, IU11121.Forcing.Refines P z x ∧ IU11121.Forcing.Refines P z y

theorem bound_pair {f : M.obj} (m : M.Map f (C M) (C M)) (u : PairOK A s J)
    (v : PairOK A t K) :
    Bound (W := M) (second A f m) (M.ordered s J) (M.ordered t K) ↔ Joinable A f s J t K := by
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨r,I,w,rfl⟩ := split_stock A h.1
    exact ⟨r,I,w,(edge_pair _ _ _ _ _ _ _ _).mp h.2.2,(edge_pair _ _ _ _ _ _ _ _).mp k.2.2⟩
  · rintro ⟨r,I,w,h,k⟩
    have l := (stock_pair _ _ _).mpr w
    exact ⟨_,⟨l,(stock_pair _ _ _).mpr u,(edge_pair _ _ _ _ _ _ _ _).mpr h⟩,
      l,(stock_pair _ _ _).mpr v,(edge_pair _ _ _ _ _ _ _ _).mpr k⟩

end IU13B2.Dyadic.Cross

import IU11122ExtensionBorelAgreement

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- An actual coded family of ground events may have an arbitrarily
large index set. If all events belong to this generic, one condition
from the same filter refines every event modulo null. -/
theorem ground_family_condition (pr : Probability V.toSets x b μ)
    (P : Presentation (randomOrder V.laws pr))
    {G : Set V.obj} (gen : Generic (randomOrder V.laws pr) G)
    (mf : V.Map f X b) (all : ∀ i, V.mem i X → V.app f i ∈ G) :
    ∃ p ∈ G, Positive V.toSets b μ p ∧
      ∀ i, V.mem i X → Stronger V.toSets μ p (V.app f i) := by
  obtain ⟨D,hd⟩ := V.cut P.carrier (push f (V.env X))
    (fun s => ∃ i a, V.mem i (s 2) ∧ V.atPair (s 1) i a ∧
      ∀ t, V.mem t (s 0) → ¬ V.mem t a) (by int16410)
  obtain ⟨p,gp,dec⟩ := gen.ground D
  have pos : Positive V.toSets b μ p := gen.valid _ gp
  have miss := dec.resolve_left (by
    intro hit
    obtain ⟨_,i,a,mi,edge,dis⟩ := (hd p).mp hit
    have ga := all i mi
    rw [map_at mf edge] at ga
    have va : Positive V.toSets b μ a := gen.valid _ ga
    have cap : Intersection V.toSets p a V.empty := fun t =>
      ⟨fun m => (V.laws.empty_spec _ m).elim,fun h => (dis t h.1 h.2).elim⟩
    have empty : Positive V.toSets b μ V.empty :=
      gen.valid _ ((filter_cap V.laws pr gen pos.1 va.1 cap).mpr ⟨gp,ga⟩)
    exact empty.2 pr.2.2.2.1)
  refine ⟨p,gp,pos,?_⟩
  intro i mi
  obtain ⟨u,du⟩ := difference V.laws p (V.app f i)
  refine ⟨u,du,?_⟩
  by_contra nz
  have valid : Positive V.toSets b μ u :=
    ⟨pr.1.2.2.1 _ _ _ pos.1 (mf.2 _ mi).1 du,nz⟩
  exact miss u ⟨valid,pos,agrees_sub V.laws pr fun t mt => ((du t).mp mt).1⟩
    ((hd u).mpr ⟨(P.valid u).mpr valid,i,_,mi,(mf.2 _ mi).2,
      fun t mt => ((du t).mp mt).2⟩)

/-- Enumerate queries about the entire two-dimensional table of tags
of a sequence of rational-open recipes, retaining the exact positions. -/
def RecipeQueries (V : ZFCModel.{0}) (K J T q : V.obj) :=
  V.Product V.omega V.omega J ∧ V.Product J K T ∧ V.Map q V.omega T ∧ V.Onto q V.omega T

theorem recipe_queries (cat : OpenCatalog V K) : ∃ J T q, RecipeQueries V K J T q := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨e,me,onto⟩ := open_catalog_enumeration sq cat
  obtain ⟨R,rel⟩ := V.relate K V.omega (V.env e)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (D.atPair V 5 1 0)
  have small : V.AtMost K V.omega := by
    apply disjoint_codes rel
    · intro i mi
      obtain ⟨n,mn,eq⟩ := onto _ mi
      exact ⟨n,mn,eq ▸ (me.2 _ mn).2⟩
    exact fun _ _ _ _ _ _ a b => (map_at me a).symm.trans (map_at me b)
  obtain ⟨J,jj⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,tt⟩ := V.cartesian J K
  have zero := V.laws.infinity.1.1
  have z := (jj _).mpr ⟨_,_,zero,zero,rfl⟩
  obtain ⟨q,mq,oq⟩ := onto_of_small (pair_count tt (V.omega_square jj) small)
    ⟨_,(tt _).mpr ⟨_,_,z,pad_mem cat,rfl⟩⟩
  exact ⟨J,T,q,jj,tt,mq,oq⟩

def QueryAt (V : ZFCModel.{0}) (q i n m a : V.obj) :=
  V.atPair q i (V.ordered (V.ordered n m) a)

theorem RecipeQueries.entry (h : RecipeQueries V K J T q) (mi : V.mem i V.omega) :
    ∃ n m a, V.mem n V.omega ∧ V.mem m V.omega ∧ V.mem a K ∧ QueryAt V q i n m a := by
  obtain ⟨t,a,mt,ma,eq⟩ := (h.2.1 _).mp (h.2.2.1.2 _ mi).1
  obtain ⟨n,m,mn,mm,rfl⟩ := (h.1 _).mp mt
  exact ⟨n,m,a,mn,mm,ma,by unfold QueryAt; rw [← eq]; exact (h.2.2.1.2 _ mi).2⟩

theorem RecipeQueries.hits (h : RecipeQueries V K J T q) (mn : V.mem n V.omega)
    (mm : V.mem m V.omega) (ma : V.mem a K) :
    ∃ i, V.mem i V.omega ∧ QueryAt V q i n m a := by
  obtain ⟨i,mi,eq⟩ := h.2.2.2 _ ((h.2.1 _).mpr ⟨_,_,(h.1 _).mpr ⟨_,_,mn,mm,rfl⟩,ma,rfl⟩)
  exact ⟨i,mi,by unfold QueryAt; rw [← eq]; exact (h.2.2.1.2 _ mi).2⟩

theorem RecipeQueries.unique (h : RecipeQueries V K J T q)
    {l' a' : V.obj} (p₀ : QueryAt V q i n m a) (p₁ : QueryAt V q i l l' a') :
    n = l ∧ m = l' ∧ a = a' := by
  obtain ⟨e,f⟩ := ordered_inj (M := V) ((map_at h.2.2.1 p₀).symm.trans (map_at h.2.2.1 p₁))
  exact ⟨(ordered_inj (M := V) e).1,(ordered_inj (M := V) e).2,f⟩

end
end IU11122

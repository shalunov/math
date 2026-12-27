import CrossCompare
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

theorem compared (e : Inclusion M V) (B : Stock V) (g : Generic (first M) G)
    (h : Generic (first V) H) (tr : Trace e G H) (u : M.mem a A.Q) (v : M.mem q A.Q) :
    (successor B h).below ((emb h).j (e.j a)) ((emb h).j (e.j q)) ↔
    (successor A g).below ((emb g).j a) ((emb g).j q) := by
  obtain ⟨s,J,k,rfl⟩ := split_stock A u
  obtain ⟨t,K,l,rfl⟩ := split_stock A v
  rw [e.ordered,e.ordered,(emb h).ordered,(emb h).ordered,(emb g).ordered,(emb g).ordered]
  exact (edge_pair _ _ _ _ _ _ _ _).trans ((compare_link e B g h tr k l J).trans
    (edge_pair _ _ _ _ _ _ _ _).symm)

theorem bound_test (g : Generic (first M) G) (u : PairOK A s J) (v : PairOK A t K) :
    Bound (W := Ext g) (successor A g) ((emb g).j (M.ordered s J))
      ((emb g).j (M.ordered t K)) ↔
      (∃ p ∈ G, Compare M M.omega (C M) p s (M.sUnion (M.pair J K)) t K) ∨
      (∃ p ∈ G, Compare M M.omega (C M) p t (M.sUnion (M.pair K J)) s J) := by
  rw [(emb g).ordered,(emb g).ordered]
  apply (bound_pair (real_assignment g) (refreshed g u) (refreshed g v)).trans
  apply (compatibility _ (real_assignment g) (refreshed g u) (refreshed g v)).trans
  rw [← (emb g).pair,← (emb g).pair,← image_union,← image_union]
  exact or_congr (compare_generic A g v _ _) (compare_generic A g u _ _)

theorem compatible (e : Inclusion M V) (B : Stock V) (g : Generic (first M) G)
    (h : Generic (first V) H) (tr : Trace e G H) (u : M.mem a A.Q) (v : M.mem q A.Q) :
    Bound (W := Ext h) (successor B h) ((emb h).j (e.j a)) ((emb h).j (e.j q)) ↔
    Bound (W := Ext g) (successor A g) ((emb g).j a) ((emb g).j q) := by
  obtain ⟨s,J,k,rfl⟩ := split_stock A u
  obtain ⟨t,K,l,rfl⟩ := split_stock A v
  rw [e.ordered,e.ordered,(emb h).ordered,(emb h).ordered,(emb g).ordered,(emb g).ordered]
  have x := refreshed h (pair_up e B k)
  have y := refreshed h (pair_up e B l)
  have z := refreshed g k
  have w := refreshed g l
  apply (bound_pair (real_assignment h) x y).trans
  apply (compatibility _ (real_assignment h) x y).trans
  apply Iff.trans _ ((bound_pair (real_assignment g) z w).trans (compatibility _ (real_assignment g) z w)).symm
  have r := compare_link e B g h tr k l (M.sUnion (M.pair J K))
  have d := compare_link e B g h tr l k (M.sUnion (M.pair K J))
  simp only [image_union,Inclusion.pair] at r d
  exact or_congr r d

end IU13B2.Dyadic.Cross

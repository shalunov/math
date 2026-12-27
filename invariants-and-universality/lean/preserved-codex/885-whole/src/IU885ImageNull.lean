import IU885CoinQuotient
/-! Equality on all internal quotient events. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p W R A B D T N C g ρ F S G H X Y x y : M}

def BorelMap (G : M) := MapOn G (power ωₘ) (power ωₘ) ∧
  ∀ A B, Bor A → Back G A B → Bor B

theorem pull (X F A : M) : ∃ B, IU845.Pre X F A B :=
  separation X (fun x => ∃ y, edge F x y ∧ y ∈ₘ A) (by iu884_formula)

theorem pull_iff (j : MapOn F X Y) (b : IU845.Pre X F A B)
    (t : edge F x y) : x ∈ₘ B ↔ y ∈ₘ A := by
  constructor
  · intro k
    obtain ⟨_,q',r,v⟩ := (b _).mp k
    exact j.2.2 _ _ _ r t ▸ v
  exact fun k => (b _).mpr ⟨(j.val t).1,y,t,k⟩

theorem lift_pre (j : QuotientProjection Q p) (m : MapOn G (power ωₘ) (power ωₘ))
    (u : MapOn H Q Q) (l : LiftsOn p G H) (k : IU845.Pre Q H A B)
    (a : Back p A X) (b : Back p B Y) : Back G X Y := by
  intro x
  by_cases t : x ∈ₘ power ωₘ
  · obtain ⟨r,e⟩ := j.1.2.1 _ t
    obtain ⟨y,d⟩ := m.2.1 _ t
    obtain ⟨s,h⟩ := j.1.2.1 _ (m.val d).2
    have v := ((pre_iff j.1 b e).trans (pull_iff u k (l _ _ _ _ e d h))).trans (pre_iff j.1 a h).symm
    refine v.trans ⟨fun z => ⟨t,y,d,z⟩,?_⟩
    rintro ⟨_,y',d',z⟩
    exact m.2.2 _ _ _ d' d ▸ z
  exact iff_of_false (fun k => t (((b _).mp k).1)) (fun k => t k.1)

theorem image_null (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (coin : Law c f μ) (ad : AD M)
    (h : RepresentativeLaw Q p W ρ) (d : Ledger ρ C)
    (r : JointSeries C g F S) (m : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks S x y) (u : MapOn H Q Q) (l : LiftsOn p G H)
    (a : Sub A Q) (k : IU845.Pre Q H A B) (n : ¬A ∈ₘ R) : ¬B ∈ₘ W := by
  obtain ⟨X,b⟩ := back p A
  obtain ⟨Y,e⟩ := back p B
  have z := (v.null_iff s j coin ad a b).mp n
  obtain ⟨y,q,w⟩ := completion_domination h d r m t coin ad z (lift_pre j m u l k b e)
  have cu : IU845.UnitCut ωₘ y := by
    obtain ⟨_,_,_,_,_,_,_,i,_⟩ := q
    exact (h.law.1.pair i).2
  have ey := (IU851.Join.host (model M)).emptyEq (w.empty cu s.2.2.2.1) s.2.2.2.1
  intro i
  obtain ⟨_,q',⟨_,rfl⟩|⟨a',_⟩⟩ := h.read (B:=B) (fun _ m => ((k _).mp m).1) e
  · exact s.distinct (IU851.Join.host (model M)) ((complete_unique h.law q' q).trans ey)
  exact a' i

theorem push_criterion (w : Ultra Q W) (v : Ultra Q R) (u : MapOn H Q Q)
    (i : ∀ A B, Sub A Q → IU845.Pre Q H A B → ¬A ∈ₘ R → ¬B ∈ₘ W) :
    PushOn Q W R H := by
  have z := IU851.Join.host (model M)
  refine ⟨u,fun A B a b => ⟨?_,fun k => Classical.byContradiction fun l => i _ _ a b l k⟩⟩
  intro k
  by_contra l
  obtain ⟨X,x⟩ := z.hasDiff Q A
  obtain ⟨Y,y⟩ := pull Q H X
  have d : IU845.Diff Q B Y := by
    intro q
    by_cases m : q ∈ₘ Q
    · obtain ⟨r,t⟩ := u.2.1 _ m
      exact (pull_iff u y t).trans ((x _).trans ((and_iff_right (u.val t).2).trans
        ((not_congr (pull_iff u b t)).symm.trans (and_iff_right m).symm)))
    exact iff_of_false (fun n => m ((y _).mp n).1) (fun n => m n.1)
  have no := (IU851.Join.ultrafilter (ultra851 v)).diff a x
  exact i X Y (fun _ t => ((x _).mp t).1) y (fun o => no.mp o k)
    (((IU851.Join.ultrafilter (ultra851 w)).diff (fun _ t => ((b _).mp t).1) d).mpr l)

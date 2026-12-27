import IU13BWValue

/-! Uniform rank bounds for evaluation in a possibly nonstandard
extension. Bound previous ranks with a function selected inside E. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def Stage (E : ZFCModel.{0}) (T W K a b : E.obj) :=
  ∃ X Y, E.atPair W b X ∧ E.atPair K a Y ∧ Covers E T X Y

theorem dStage (E : ZFCModel.{0}) (t w k a b : Nat) :
    E.D (fun s => Stage E (s t) (s w) (s k) (s a) (s b)) := by
  unfold Stage
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  exact (ZFCModel.D.atPair E (w+2) (b+2) 1).both
    ((ZFCModel.D.atPair E (k+2) (a+2) 0).both (dCovers E (t+2) 1 0))

theorem stage_iff (v : levels M δ V)
    {K a : (extension A g).obj} (w : levels (extension A g) (check A g δ) K)
    (ha : (extension A g).mem a (check A g δ)) (hb : M.mem b δ) :
    Stage (extension A g) T (check A g V) K a (check A g b) ↔
      Covers (extension A g) T (check A g (M.app V b)) ((extension A g).app K a) := by
  obtain ⟨_,r⟩ := v.1
  obtain ⟨_,q⟩ := w.1
  constructor
  · rintro ⟨X,Y,m,n,p⟩
    obtain ⟨u,hu,e⟩ := (old_members A g _ _).mp m
    obtain ⟨i,hi,rfl⟩ := r.1 _ hu
    rw [old_ordered] at e
    obtain ⟨j₁,j₂⟩ := ordered_inj (M := extension A g) e
    rw [← check_injective A g j₁,j₂,map_at q n]
    exact p
  · exact fun h => ⟨_,_,((base A g).graph _ _ _).mpr (r.2 _ (below_top hb)).2,
      (q.2 _ (below_top ha)).2,h⟩

theorem step_bound (h : Inaccessible M δ) (s : Small M δ A.carrier)
    (v : levels M δ V) {K a : (extension A g).obj}
    (w : levels (extension A g) (check A g δ) K)
    (ha : (extension A g).mem a (check A g δ))
    (prev : ∀ i, (extension A g).mem i a →
      ∃ z, (extension A g).mem z (check A g δ) ∧ Stage (extension A g) T (check A g V) K i z) :
    ∃ u, M.mem u δ ∧ ∀ i, (extension A g).mem i a →
      Covers (extension A g) T (check A g (M.app V u)) ((extension A g).app K i) := by
  let E := extension A g
  obtain ⟨F,m⟩ := E.relate a (check A g δ) (push T (push (check A g V) (E.env K)))
    (fun r => Stage E (r 2) (r 3) (r 4) (r 0) (r 1)) (dStage E 5 6 7 0 1)
  change E.Rel a (check A g δ) F (Stage E T (check A g V) K) at m
  obtain ⟨l,q,p⟩ := select m prev
  have o := inaccessible_upward A g h s
  obtain ⟨u,hu,t⟩ := small_bound o ⟨_,ha,E.refl_bound a⟩ q
  obtain ⟨c,hc,rfl⟩ := (old_members A g _ _).mp hu
  refine ⟨c,hc,?_⟩
  intro i hi
  obtain ⟨d,hd,eq⟩ := (old_members A g _ _).mp (t _ hi)
  have b := p _ hi
  rw [← eq] at b
  have z := (stage_iff A g v w (o.1.1.1 _ ha _ hi) (h.1.1.1 _ hc _ hd)).mp b
  intro y hy
  obtain ⟨u,mu,vv⟩ := z y hy
  exact ⟨_,sub_image (base A g) (v.mono h.1.1 (below_top hc) hd) _ mu,vv⟩

end IU13B1.SmallNames

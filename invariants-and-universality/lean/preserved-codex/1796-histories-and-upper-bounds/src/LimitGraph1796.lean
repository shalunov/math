import BoundedCarrier1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R N A W U d b F V σ : M.obj}

def LimitCode (M : ZFCModel.{0}) (Q U f z : M.obj) :=
  ∀ a, M.mem a Q → (M.mem a z ↔ ∃ t, M.mem t Q ∧ Ground.Below M t a ∧
    ¬Ground.Below M a t ∧ UpperOften M U f t)

theorem limit_code_iff (q : Fractions M Q) (u : MaxFIP M W U)
    {f : M.obj} (m : M.Map f W R) (z : M.obj) :
    LimitCode M Q U f z ↔ CutLimit M U f z := by
  constructor
  · intro h r
    rw [h _ (q.has r)]
    constructor
    · rintro ⟨a,ha,l,t,e⟩
      obtain ⟨s,rfl⟩ := (q _).mp ha
      exact ⟨s,⟨below_iff.mp l,fun w => t (below_iff.mpr w)⟩,(often_iff u m _).mp e⟩
    · rintro ⟨a,⟨l,t⟩,e⟩
      exact ⟨_,q.has a,below_iff.mpr l,fun k => t (below_iff.mp k),(often_iff u m _).mpr e⟩
  · intro h a ha
    obtain ⟨r,rfl⟩ := (q _).mp ha
    rw [h]
    constructor
    · rintro ⟨t,⟨l,w⟩,e⟩
      exact ⟨_,q.has t,below_iff.mpr l,fun j => w (below_iff.mp j),(often_iff u m _).mpr e⟩
    · rintro ⟨t,ht,l,w,e⟩
      obtain ⟨s,rfl⟩ := (q _).mp ht
      exact ⟨s,⟨below_iff.mp l,fun j => w (below_iff.mpr j)⟩,(often_iff u m _).mp e⟩

theorem wide_subst {x f : M.obj} (n : M.Map d X R) (a : M.Map x W X) (p : M.Map f W R) :
    Subst M d x f ↔ ∀ i, M.mem i W → M.app f i = M.app d (M.app x i) := by
  refine ⟨fun h _ l => map_at p (h _ _ _ (a.2 _ l).2 (n.2 _ (a.2 _ l).1).2),?_⟩
  intro h i j z u v
  have k := (pair_domain a u).1
  rw [← map_at n v,← map_at a u,← h i k]
  exact (p.2 _ k).2

def LimitGraph (M : ZFCModel.{0}) (R W U A d b : M.obj) :=
  M.Map b A R ∧ ∀ x, M.mem x A → ∃ f, M.Map f W R ∧
    (∀ i, M.mem i W → M.app f i = M.app d (M.app x i)) ∧ CutLimit M U f (M.app b x)

theorem limit_graph (q : Fractions M Q) (r : CutLine M Q R) (u : MaxFIP M W U)
    (n : M.Map d X R) (s : ∀ x, M.mem x A → M.Map x W X)
    (l : ∀ x, M.mem x A → BoundedRow M U d x) : ∃ b, LimitGraph M R W U A d b := by
  obtain ⟨H,h⟩ := M.relate A R (push Q (push U (push d (push W (M.env R)))))
    (fun t => ∃ f, M.Map f (t 5) (t 6) ∧ Subst M (t 4) (t 0) f ∧ LimitCode M (t 2) (t 3) f (t 1))
    (by
      unfold Subst LimitCode UpperOften
      repeat first | apply dBelow | apply D.graph | apply D.atPair | apply D.atom |
        apply D.neg | apply D.iff | apply D.imp | apply D.every | apply D.both | apply D.some)
  change M.Rel A R H (fun x z => ∃ f, M.Map f W R ∧ Subst M d x f ∧ LimitCode M Q U f z) at h
  obtain ⟨b,m,t⟩ := ZFCModel.select h (fun x hx => by
    obtain ⟨f,p,j⟩ := post (s _ hx) n
    obtain ⟨a,B,v,e⟩ := l _ hx
    obtain ⟨z,hz,c⟩ := cut_limit u q p ⟨a,B,v,fun i hi => by
      dsimp only
      rw [j _ (u.sub v _ hi)]
      exact e _ hi⟩
    exact ⟨z,(r _).mpr hz,f,p,(wide_subst n (s _ hx) p).mpr j,(limit_code_iff q u p z).mpr c⟩)
  refine ⟨b,m,?_⟩
  intro x hx
  obtain ⟨f,p,j,w⟩ := t _ hx
  exact ⟨f,p,(wide_subst n (s _ hx) p).mp j,(limit_code_iff q u p _).mp w⟩

theorem LimitGraph.exact_value (a : LimitGraph M R W U A d b) (q : Fractions M Q)
    (r : CutLine M Q R) (u : MaxFIP M W U) {x y : M.obj} (hx : M.mem x A) (hy : M.mem y R)
    (e : Large M U (fun i => M.app d (M.app x i) = y)) : M.app b x = y := by
  obtain ⟨f,_,k,v⟩ := a.2 _ hx
  obtain ⟨B,s,l⟩ := e
  exact v.exact_value u q ((r _).mp (a.1.2 _ hx).1) ((r _).mp hy)
    ⟨B,s,fun _ i => (k _ (u.sub s _ i)).trans (l _ i)⟩

end IU1796.History
